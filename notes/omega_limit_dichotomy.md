# Every ω-limit set of the 4-d antithetic system is $\{e\}$ or a periodic orbit

**System.**
$$
\dot x_1=\alpha_1-\alpha_2x_1x_4,\quad \dot x_2=\alpha_3x_1-\alpha_4x_2,\quad \dot x_3=\alpha_5x_2-\alpha_6x_3,\quad \dot x_4=\alpha_7x_3-\alpha_8x_1x_4,
\qquad \alpha_i>0,
$$
on $\mathbb R^4_+$. It has a unique equilibrium $e\in\operatorname{int}\mathbb R^4_+$. Let $A:=J(e)$, and write $\varphi_t$ for the flow.

**Theorem.** For every choice of $\alpha_i>0$ and every $x_0\in\mathbb R^4_+$, $\omega(x_0)$ is either $\{e\}$ or a non-constant periodic orbit.

Moreover, when $e$ is not Lyapunov stable, the set of $x_0$ with $x(t)\to e$ is the stable set of $e$. That set is a 2-dimensional manifold tangent to the stable eigenspace $E_3$. Every other trajectory converges to a periodic orbit.

The proof uses only:
- boundedness from Wafi–de Oliveira–Sontag (SCL 2026, Cor. 1);
- Prop. 2 of Margaliot–Wu–Sontag (CDC 2025): if $e\notin\omega(x_0)$, then $\omega(x_0)$ is a periodic orbit;
- strong 2-cooperativity (Weiss–Margaliot 2021);
- standard local invariant-manifold facts.

Notation: $P^2_-=\{s^-\le 1\}$ is closed, and $P^2_+=\{s^+\le 1\}$ is its interior.

---

## 0. Standing facts

**(F1) Differences with $e$ are strongly 2-positive.**
For any solution $x(t)$ in $\mathbb R^4_+$, the difference $z:=x-e$ satisfies
$$
\dot z=M(t)z,\qquad M(t)=\int_0^1 J(e+sz(t))\,ds .
$$
$M(t)$ has the sign pattern (6) of the CDC paper. Its $(1,4)$ entry is $-\alpha_2(e_1+x_1(t))/2\le-\alpha_2e_1/2<0$, so the cycle $1\to2\to3\to4\to1$ makes $M(t)$ irreducible for **every** $t$ (we do not even need $x_1>0$). By Weiss–Margaliot:

$$
s^-(z(t_0))\le1\ \Longrightarrow\ s^+(z(t))\le1\quad\forall t>t_0 .
$$

The same holds for the constant matrix $A$: for $t>0$, $e^{At}$ maps $P^2_-\setminus\{0\}$ into $P^2_+$.

**(F2) Spectrum.** Order the eigenvalues of $A$ by real part, with conjugate pairs adjacent.
- $\operatorname{Re}\lambda_2>\operatorname{Re}\lambda_3$. This follows because $A^{[2]}$ is Metzler and irreducible (proof of Lemma 3, CDC). That argument does not use instability, so it holds for all parameters.
- $\operatorname{Re}\lambda_3,\operatorname{Re}\lambda_4<0$ always. The characteristic coefficients $\beta_i$ are all positive, so there is no real eigenvalue $\ge0$. If $\operatorname{Re}\lambda_3\ge0$, then $\lambda_3,\lambda_4$ would be a conjugate pair with $\operatorname{Re}\lambda_1\ge\operatorname{Re}\lambda_2\ge\operatorname{Re}\lambda_3\ge0$. Then $\operatorname{tr}A\ge0$, which contradicts $\operatorname{tr}A=-\beta_3<0$.

Let $E_1$ and $E_3$ be the real generalized eigenspaces of $\{\lambda_1,\lambda_2\}$ and $\{\lambda_3,\lambda_4\}$. Then $\mathbb R^4=E_1\oplus E_3$, and both are $A$-invariant.

**(F3) $P^2_-$ contains no 3-dimensional subspace.**
Let $S$ be 3-dimensional. Take any oscillatory $4\times4$ matrix and let $\mathcal V^4_3$ be the span of its 3rd and 4th eigenvectors. By CDC Prop. 1, every $v\in\mathcal V^4_3\setminus\{0\}$ has $s^-(v)\ge2$. Since $\dim S+\dim\mathcal V^4_3=5>4$, $S$ meets $\mathcal V^4_3\setminus\{0\}$.

---

## 1. Spectral lemma: where the eigenspaces sit relative to the cone

**Lemma S.** Let $K\subset\mathbb R^4$ be a closed cone with $\lambda K=K$ for all $\lambda\in\mathbb R$, and suppose $K$ contains no 3-dimensional subspace. Suppose further that:
- $e^{Bt}(K\setminus\{0\})\subset\operatorname{int}K$ for $t>0$;
- the spectrum of $B$ splits into a top pair (generalized eigenspace $E_{\rm top}$) and a bottom pair (generalized eigenspace $E_{\rm bot}$) with $\operatorname{Re}(\text{top})>\operatorname{Re}(\text{bot})$.

Then $E_{\rm bot}\cap K=\{0\}$.

*Proof.* Suppose $0\ne w\in E_{\rm bot}\cap K$.

*Case (a): $B|_{E_{\rm bot}}$ has eigenvalues $\mu\pm i\nu$ with $\nu\ne0$.* In a suitable basis, $e^{Bt}|_{E_{\rm bot}}=e^{\mu t}R(\nu t)$, where $R$ is a rotation. So the forward orbit of $w$ meets every ray of $E_{\rm bot}$, and hence $E_{\rm bot}\setminus\{0\}\subset\operatorname{int}K$.

Now take $y=p+w'$ with $p\in E_{\rm top}$ and $0\ne w'\in E_{\rm bot}$. As $T\to\infty$ we have $|e^{-BT}p|/|e^{-BT}w'|\to0$, because of the spectral gap. So the direction of $e^{-BT}y$ approaches the unit circle of $E_{\rm bot}$. That circle is a compact subset of the open set $\operatorname{int}K$, so $e^{-BT}y\in\operatorname{int}K$ for large $T$. Then $y=e^{BT}(e^{-BT}y)\in\operatorname{int}K$.

Such $y$ are dense in $\mathbb R^4$ and $K$ is closed, so $K=\mathbb R^4$. This is a contradiction.

*Case (b): real eigenvalues.* The projective flow of a real $2\times2$ system with real spectrum sends every direction to an eigendirection. The set $E_{\rm bot}\cap K$ is closed and forward invariant, so it contains a real eigenvector $v$ with $Bv=\mu v$. Then $v=e^{-\mu t}e^{Bt}v\in\operatorname{int}K$.

On the invariant 3-space $F=E_{\rm top}\oplus\mathbb Rv$, every $y=p+cv$ with $c\ne0$ satisfies $e^{-BT}y/|e^{-BT}y|\to\pm v$. Exactly as in case (a), this gives $y\in\operatorname{int}K$. By density and closedness, $F\subset K$. This contradicts the assumption that $K$ contains no 3-dimensional subspace. $\square$

**Corollary S.** Let $A=J(e)$. Then:
1. $E_1\setminus\{0\}\subset P^2_+$, that is, $s^+\le1$ on $E_1\setminus\{0\}$.
2. $E_3\setminus\{0\}\subset\{s^-\ge2\}$, the open complement of $P^2_-$.

*Proof.*
- Part 2: apply Lemma S with $B=A$ and $K=P^2_-$, using (F1) and (F3).
- Part 1: apply Lemma S with $B=-A$ and $K'=\{s^+\ge2\}\cup\{0\}=\mathbb R^4\setminus P^2_+$. The top pair of $-A$ spans $E_3$ and the bottom pair spans $E_1$, so the lemma gives $E_1\cap K'=\{0\}$. The hypotheses hold:
  - $K'$ is closed.
  - $K'=DP^2_-$ with $D=\operatorname{diag}(1,-1,1,-1)$, because $s^-(Dx)=3-s^+(x)$. So $K'$ contains no 3-dimensional subspace.
  - Its interior is $\mathbb R^4\setminus P^2_-$.
  - $e^{-At}$ maps $K'\setminus\{0\}$ into that interior. Otherwise $e^{-At}x\in P^2_-$ would give $x=e^{At}e^{-At}x\in P^2_+$. $\square$

*Remarks.*
- Part 1 is Remark 2 of the CDC paper (citing Alseidi et al.).
- Part 2 is used **implicitly** in the CDC proof of Prop. 3. There, Corollary 1 is applied with $\mathcal V$ equal to the span of the 3rd and 4th columns of $T^{-1}$, which is $E_3$. That requires $E_3\setminus\{0\}\subset\{s^+\ge2\}$, which the paper does not verify. Corollary S supplies it.

**Quantitative consequence (CDC Lemma 2).** Write $z=z_1+z_3$ with $z_i\in E_i$. There are constants $c,c'>0$ such that:
$$
s^+(z)\ge2\ \Rightarrow\ |z_3|\ge c|z|,\qquad\qquad s^+(z)\le1\ \Rightarrow\ |z_1|\ge c'|z| .
$$
For the first, use the open cone $Q=P^2_+\supset E_1\setminus\{0\}$ and project onto $E_3$. For the second, use the open cone $\{s^-\ge2\}\supset E_3\setminus\{0\}$ and project onto $E_1$.

---

## 2. Proof of the theorem

Fix $x_0\ne e$ and let $z(t)=x(t)-e$. Note $z(t)\neq0$ for all $t$. The trajectory is bounded (SCL), so $\omega:=\omega(x_0)$ is nonempty, compact, connected and invariant. If $e\notin\omega$, CDC Prop. 2 shows $\omega$ is a periodic orbit. **So assume $e\in\omega$.** By (F1) exactly one of two cases holds.

### Case I: $s^-(z(t))\ge2$ for all $t\ge0$. Then $x(t)\to e$.

Here $s^+(z(t))\ge2$, so $|z_3(t)|\ge c|z(t)|$. The dynamics are
$$
\dot z_3=Az_3+\pi_3g(z),\qquad g(z)=(-\alpha_2z_1z_4,0,0,-\alpha_8z_1z_4)^\top,\quad |g(z)|\le k|z|^2 .
$$
Since $\sigma(A|_{E_3})\subset\{\operatorname{Re}<0\}$ by (F2), there is a norm $|\cdot|_P$ on $E_3$ and $\mu>0$ with $\langle Aw,w\rangle_P\le-\mu|w|_P^2$. Using $|z|\le|z_3|/c$,
$$
\tfrac{d}{dt}|z_3|_P^2\le-2\mu|z_3|_P^2+2k''|z_3|_P^3 .
$$
Because $e\in\omega$, there is a $t_1$ with $|z_3(t_1)|_P<\mu/(2k'')$. From then on, $|z_3|_P$ decays exponentially, and $|z|\le|z_3|/c\to0$. So $\omega=\{e\}$.

No hyperbolicity is needed here: (F2) holds for all parameters.

### Case II: $s^-(z(t_0))\le1$ for some $t_0$. Then $\omega=\{e\}$ again.

By (F1), $z(t)\in P^2_+$ for all $t>t_0$. Since $P^2_-$ is closed, $r-e\in P^2_-$ for every $r\in\omega$. Applying (F1) to the solution through $r$:
$$
(\ast)\qquad r\in\omega\setminus\{e\}\ \Longrightarrow\ \varphi_t(r)-e\in P^2_+\ \ \forall t>0 .
$$
Suppose $\omega\ne\{e\}$; we derive a contradiction.

- **IIa. $e$ is Lyapunov stable.** This includes $\operatorname{Re}\lambda_1<0$. Since $e\in\omega$, for every $\varepsilon>0$ the trajectory eventually stays in $B_\varepsilon(e)$. So $\omega=\{e\}$.
- **IIb. $\operatorname{Re}\lambda_1>0$.** By (F2), $e$ is a hyperbolic saddle with $E^u=E_1$, $E^s=E_3$, and $\dim W^s(e)=2$. By the Butler–McGehee lemma, $\omega$ contains some $r\in W^s(e)\setminus\{e\}$. As $t\to\infty$, the direction of $\varphi_t(r)-e$ approaches the unit sphere of $E_3$. That sphere is a compact subset of the open set $\{s^-\ge2\}$ by Corollary S(2). So eventually $s^-(\varphi_t(r)-e)\ge2$, which contradicts $(\ast)$.
  (Alternatively, the CDC argument with $V=|z_1|^2$ works, now that Corollary S(2) is available.)
- **IIc. $\operatorname{Re}\lambda_1=0$ (Hopf point) and $e$ is not Lyapunov stable.** Then $\lambda_{1,2}=\pm i\nu$ with $\nu\ne0$ (since $\beta_0>0$), and $\operatorname{Re}\lambda_{3,4}<0$.
  - There is a 2-dimensional $C^k$ center manifold $W^c$ tangent to $E_1$. By Pliss's reduction principle, $e$ is unstable for the flow restricted to $W^c$.
  - On $W^c$, $e$ is monodromic, so the first-return map $P(\rho)$ on a ray is defined. If $P$ had fixed points accumulating at $0$, or if $P(\rho)\le\rho$ near $0$, then $e$ would be stable. Hence $P(\rho)>\rho$ on some $(0,\rho_0)$, and $e$ is a repelling focus on $W^c$.
  - Consequently $\{e\}$ is an isolated invariant set. By asymptotic phase, any solution converging to $e$ does so at an exponential rate. So it lies in the strong stable manifold $W^{ss}(e)$, which is tangent to $E_3$.
  - The Butler–McGehee lemma for isolated invariant sets gives $r\in\omega\cap W^{ss}(e)\setminus\{e\}$. The same contradiction as in IIb follows.

Hence $\omega=\{e\}$ whenever $e\in\omega$. $\blacksquare$

**Byproducts.**
- If $e$ is unstable, every trajectory that has $s^-(x(t_0)-e)\le1$ at some time converges to a periodic orbit. This strengthens CDC Prop. 3: no hypothesis at $t=0$ is needed, only at some time, and the Hopf case is covered.
- A trajectory converges to $e$ iff $s^-(x(t)-e)\ge2$ for all $t$ and $e\in\omega$.

---

## 3. Remark: an alternative route via Mallet-Paret–Smith

Set $y:=\alpha_8x_1-\alpha_2x_4$. Then
$$
\dot x_1=\alpha_1-\alpha_8x_1^2+x_1y,\quad \dot x_2=\alpha_3x_1-\alpha_4x_2,\quad \dot x_3=\alpha_5x_2-\alpha_6x_3,\quad \dot y=\alpha_1\alpha_8-\alpha_2\alpha_7x_3 .
$$
This is a **monotone cyclic feedback system** $y\to x_1\to x_2\to x_3\to y$ with signs $(x_1>0,+,+,-)$, i.e. negative feedback, on the convex domain $\{x_1>0\}$. The CDC paper says these results do not seem to apply, but in these coordinates they do.

The ω-limit sets lie in $\{x_1>0\}$, because $x_1$ is eventually bounded below. So the Mallet-Paret–Smith (1990) Poincaré–Bendixson theorem applies directly: $\omega$ is a periodic orbit, or it consists of $e$ together with orbits homoclinic to $e$. That already rules out chaos.

Homoclinic loops are then excluded by the same counting as above. Such a loop would leave $e$ tangent to $E_1$, where the cyclic count is $N=1$, and return tangent to $E_3$, where $N=3$. But $N$ is non-increasing along the loop.

---

## 4. Numerical checks (scripts in `numerics/`)

- **Corollary S.** Tested at 400 random parameter sets ($\log\alpha_i\sim U[-2.5,2.5]$) using 60-digit arithmetic, with a 360-point sweep of each eigenspace. There were no violations of $s^+\le1$ on $E_1$ and none of $s^-\ge2$ on $E_3$. A float64 sweep over $e^{\pm4}$ ranges did report apparent violations. Each one we inspected was roundoff: an eigenvalue printing as $0$, or entries of size about $10^{-10}$, at condition numbers up to $10^6$.
- **Case IIc occurs.** Along random 1-parameter paths, we found Hopf points with first Lyapunov coefficient of both signs (223 positive, 206 negative, out of 429 found).
  - Positive example: $\alpha\approx(0.740,14.99,0.477,0.190,1.363,0.857,3.475,17.21)$, $\ell_1\approx+0.014$. Simulation confirms it is subcritical: at $\alpha_1\to0.998\,\alpha_1$, $e$ is locally asymptotically stable yet a large stable cycle coexists (bistability).
  - Negative example: amplitude scales like $\sqrt{\varepsilon}$, consistent with a supercritical bifurcation.
  - So at subcritical Hopf points, $e$ is a weakly repelling non-hyperbolic focus. That is why Case IIc is needed. It is not a counterexample: the proof covers it.

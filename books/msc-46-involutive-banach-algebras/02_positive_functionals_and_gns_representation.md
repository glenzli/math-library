# 第二章　怎样从正读数构造内积和表示

在二元群的卷积代数里，对两个群元素的系数作不同组合，可以分别读出和与差。在一般带对合的代数里，也可能只选定一个标量读数，再由这个读数比较两个元素。只要它给每个形如 $x^*x$ 的元素非负读数，就能构造半正定内积。要让代数继续作用在这套测量所产生的 Hilbert 空间上，还得证明读数为零的向量在左乘后仍读作零。

## 2.1 正性先给出一个半正定内积

固定[第一章](01_banach_star_algebras_and_group_convolution.md)定义的复 Banach 对合代数 $A$，单位满足 $\|1\|=1$，对合共轭线性、反转乘积并且等距。内积取第一变量线性。

**定义 2.1（正泛函）。** 复线性泛函 $\varphi:A\to\mathbb C$ 称为正泛函，如果对每个 $x\in A$，$\varphi(x^*x)$ 是非负实数。连续性暂不加入定义。

**命题 2.2（共轭对称与 Cauchy–Schwarz）。** 对正泛函 $\varphi$，有 $\varphi(a^*)=\overline{\varphi(a)}$。定义 $B_\varphi(x,y)=\varphi(y^*x)$，则 $B_\varphi$ 是共轭对称的半正定型，且

$$
|B_\varphi(x,y)|^2\leq B_\varphi(x,x)B_\varphi(y,y).
$$

**证明。** 若 $b^*=b$，恒等式 $4b=(1+b)^*(1+b)-(1-b)^*(1-b)$ 表明 $\varphi(b)$ 是两个实数之差的四分之一，故为实数。每个 $a$ 都可写作 $b+ic$，其中 $b=(a+a^*)/2$、$c=(a-a^*)/(2i)$ 自伴。于是 $\varphi(a^*)=\varphi(b)-i\varphi(c)=\overline{\varphi(a)}$，这也给 $B_\varphi$ 的共轭对称性。两变量的线性与共轭线性来自乘法和对合，而 $B_\varphi(x,x)\geq0$ 由正性给出。

若 $B_\varphi(y,y)>0$，将 $x-\gamma y$ 代入半正定性并取 $\gamma=B_\varphi(x,y)/B_\varphi(y,y)$，展开可得

$$
0\leq B_\varphi(x,x)-\frac{|B_\varphi(x,y)|^2}{B_\varphi(y,y)} .
$$

若 $B_\varphi(y,y)=0$，取 $\gamma=tB_\varphi(x,y)$，其中 $t>0$。展开后得到 $0\leq B_\varphi(x,x)-2t|B_\varphi(x,y)|^2$ 对所有 $t$ 成立，所以 $B_\varphi(x,y)=0$。两种情形合起来即为所求不等式。

## 2.2 自伴平方根怎样控制左乘

若 $a$ 是 Hilbert 空间上的算子，可以直接用谱论比较 $\|a\xi\|$ 与 $\|\xi\|$。在抽象的 $A$ 中，先用范数收敛的级数构造平方根，可以把所需不等式变成正泛函定义中允许使用的平方。

**引理 2.3（严格范数余量的自伴平方根）。** 对任意 $a\in A$ 和实数 $\lambda>\|a\|$，存在自伴元素 $b\in A$ 满足 $b^*b=\lambda^2 1-a^*a$。

**证明。** 令 $d=\lambda^{-2}a^*a$。因为对合等距且范数次乘，$\|d\|\leq\lambda^{-2}\|a\|^2<1$，且 $d$ 自伴。取实系数序列 $c_0=1$、$c_{n+1}=(2n-1)c_n/[2(n+1)]$，其中 $n\geq0$。这些系数的绝对值至多 $1$。标量幂级数 $p(z)=\sum_{n\geq0}c_nz^n$ 在 $|z|<1$ 收敛，系数递推等价于

$$
(1-z)p'(z)=-\tfrac12 p(z).
$$

对 $p(z)^2=\sum_{n\geq0}d_nz^n$，故有 $(1-z)(p^2)'=-p^2$。比较系数，$d_0=1$ 且 $(n+1)d_{n+1}=(n-1)d_n$。因此 $d_1=-1$、$d_n=0$ 对 $n\geq2$ 成立，也就是 $p(z)^2=1-z$。

在 $A$ 中，$\sum_n c_n d^n$ 按范数绝对收敛，因为 $\|d\|<1$。乘两个这样的和时，双重级数按次乘界仍绝对收敛，可以依 $d$ 的幂数重排。因此同一系数恒等式给 $p(d)^2=1-d$。各项都自伴，且对合等距而连续，故 $p(d)^*=p(d)$。取 $b=\lambda p(d)$ 就有 $b^*b=\lambda^2(1-d)=\lambda^2 1-a^*a$。

**推论 2.4（左乘界与正泛函范数）。** 对正泛函 $\varphi$ 与 $a,x\in A$，

$$
\varphi(x^*a^*a x)\leq \|a\|^2\varphi(x^*x),\qquad
\|\varphi\|=\varphi(1).
$$

**证明。** 取引理 2.3 中的 $b$，由正性得

$$
0\leq\varphi((bx)^*(bx))
=\lambda^2\varphi(x^*x)-\varphi(x^*a^*a x).
$$

令 $\lambda\downarrow\|a\|$ 得第一条。再由命题 2.2 对 $x,1$ 使用 Cauchy–Schwarz，并取第一条中左乘元素为 $x$、被乘元素为 $1$，得到

$$
|\varphi(x)|^2\leq \varphi(x^*x)\varphi(1)
\leq \|x\|^2\varphi(1)^2.
$$

故 $\varphi$ 连续且范数至多 $\varphi(1)$。取 $x=1$，因 $\|1\|=1$，得到反向不等式。

## 2.3 删去测不到的向量，再完成空间

**定理 2.5（Gelfand–Naimark–Segal 表示）。** 对 $A$ 的每个正泛函 $\varphi$，存在复 Hilbert 空间 $H_\varphi$、含幺对合代数同态 $\pi_\varphi:A\to\mathcal B(H_\varphi)$ 及向量 $\xi_\varphi\in H_\varphi$，使

$$
\|\pi_\varphi(a)\|\leq\|a\|,\qquad
\varphi(a)=\langle\pi_\varphi(a)\xi_\varphi,\xi_\varphi\rangle,\qquad
\overline{\{\pi_\varphi(a)\xi_\varphi:a\in A\}}=H_\varphi .
$$

最后一条称 $\xi_\varphi$ 为循环向量。若 $\varphi=0$，允许 $H_\varphi=\{0\}$。

**证明。** 令 $N_\varphi=\{x\in A:B_\varphi(x,x)=0\}$。Cauchy–Schwarz 说明 $x\in N_\varphi$ 时对所有 $y$ 有 $B_\varphi(x,y)=0$。反过来，若每个这样的配对都是零，取 $y=x$ 即得 $x\in N_\varphi$，所以 $N_\varphi$ 是线性子空间。更重要的是，推论 2.4 给 $B_\varphi(ax,ax)\leq\|a\|^2 B_\varphi(x,x)$，故 $a N_\varphi\subseteq N_\varphi$ 对每个 $a$ 成立，也就是 $N_\varphi$ 是左理想。

在商空间 $A/N_\varphi$ 上定义 $\langle[x],[y]\rangle=B_\varphi(x,y)$。因零空间的配对都为零，这与代表元无关，而且商上的内积正定。将此内积空间完成，得到 $H_\varphi$。对每个 $a\in A$，在稠密商空间上定义 $\pi_\varphi(a)[x]=[ax]$。左理想性质给良定义，而左乘界给 $\|\pi_\varphi(a)[x]\|\leq\|a\|\|[x]\|$，故可唯一连续延伸到 $H_\varphi$，保持同一范数界。

在稠密商空间上先由代数乘法核对 $\pi_\varphi(a b)=\pi_\varphi(a)\pi_\varphi(b)$ 和 $\pi_\varphi(1)=I$，继而由连续性得到全空间等式。又因

$$
\langle\pi_\varphi(a)[x],[y]\rangle
=\varphi(y^*a x)
=\langle[x],\pi_\varphi(a^*)[y]\rangle,
$$

所以 $\pi_\varphi(a)^*=\pi_\varphi(a^*)$。取 $\xi_\varphi=[1]$，便有 $\pi_\varphi(a)\xi_\varphi=[a]$，所以这些向量的集合在 $H_\varphi$ 中稠密。对 $[a]$ 与 $[1]$ 取内积，恰好得到 $\varphi(a)$。

## 2.4 二元群的两种读数怎样合成一个表示

回到第一章的二元群代数，元素为 $a=\alpha1+\beta u$，且 $u^*=u$、$u^2=1$。对 $0\leq t\leq1$，定义

$$
\varphi_t(a)=t(\alpha+\beta)+(1-t)(\alpha-\beta).
$$

因为 $a\mapsto\alpha+\beta$ 与 $a\mapsto\alpha-\beta$ 都保乘法和对合，

$$
\varphi_t(a^*a)=t|\alpha+\beta|^2+(1-t)|\alpha-\beta|^2.
$$

所以 $\varphi_t$ 正且 $\varphi_t(1)=1$。当 $0<t<1$，零空间只含零元素，商空间可以记成坐标 $(\alpha+\beta,\alpha-\beta)$，内积用权 $t,1-t$。左乘 $a$ 在这两个坐标上分别乘 $\alpha+\beta,\alpha-\beta$，故其算子范数就是 $\max\{|\alpha+\beta|,|\alpha-\beta|\}$。取 $a=1+i u$，这一范数等于 $\sqrt2$，而原代数范数等于 $2$。当 $t=1$ 或 $0$，其中一个权消失，零空间正好删去那个未被测量的坐标，得到一维表示。

## 习题

<div data-mb-exercise="involutive-banach-02-01">

**2.1** 设 $\varphi$ 为正泛函。证明若 $\varphi(1)=0$，则 $\varphi=0$。另若 $\varphi(x^*x)=0$，证明 $\varphi(bx)=0$ 对每个 $b\in A$ 成立。

</div>

<div data-mb-exercise="involutive-banach-02-02">

**2.2** 在二元群卷积代数中，利用 $e_\pm=(1\pm u)/2$ 证明任一满足 $\varphi(1)=1$ 的正泛函都形如第 2.4 节中的 $\varphi_t$，且 $t$ 唯一。

</div>

<div data-mb-exercise="involutive-banach-02-03">

**2.3** 对可数离散群 $G$，在 $\ell^1(G)$ 中令 $\varphi(a)=a(e)$。证明它正且归一化，识别 $H_\varphi$、循环向量与 $\pi_\varphi$，并和第一章的左正则表示比较。

</div>

<div data-mb-exercise="involutive-banach-02-04">

**2.4** 设 $\Psi:A\to\mathcal B(H)$ 是含幺对合代数同态，先不假设它连续。只用引理 2.3 与 Hilbert 空间中的算子作用，证明 $\|\Psi(a)\|\leq\|a\|$ 对每个 $a$ 成立。

</div>

<div data-mb-exercise="involutive-banach-02-05">

**2.5** 设含幺对合代数同态 $\rho:A\to\mathcal B(H)$ 有循环向量 $\eta$，并且 $\varphi(a)=\langle\rho(a)\eta,\eta\rangle$。证明映射 $[a]\mapsto\rho(a)\eta$ 从 GNS 商空间延伸为一个酉同构 $H_\varphi\to H$。说明它怎样联系两个表示和两个循环向量。

</div>

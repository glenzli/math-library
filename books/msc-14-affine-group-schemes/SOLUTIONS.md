# 习题解答

## 第一章　群律如何写进坐标环

<div data-mb-solution="ags-natural-additive-answer" data-mb-for="ags-natural-additive">

**解答 1.1。** 取 $f(t)=F_{k[t]}(t)$。任给 $r\in R$，有唯一求值同态 $k[t]\to R$ 将 $t$ 送到 $r$。由自然性，$F_R(r)$ 是 $f$ 沿这条同态取值的结果。反过来，任意 $f\in k[t]$ 的求值都和代数同态相容，所以给出自然族。若所有 $F_R$ 保持加法，取 $R=k[x,y]$、$r=x$ 与 $r'=y$，得到 $f(x+y)=f(x)+f(y)$，又有 $f(0)=0$。若 $f$ 的最高次数是 $d\geq2$，最高次项系数为 $c_d\ne0$，等式左边的 $x^{d-1}y$ 项系数是 $dc_d\ne0$，右边这一项系数为零，矛盾。因此 $f(t)=ct$，其中 $c\in k$，包括 $c=0$。每个这样的多项式都给出所需加法映射。

</div>

<div data-mb-solution="ags-upper-unitriangular-answer" data-mb-for="ags-upper-unitriangular">

**解答 1.2。** 记 $M(a,b,c)$ 为三项分别为 $a,b,c$ 的矩阵。三项可在 $R$ 中任取，代表环是 $k[x,y,z]$。矩阵乘法与取逆给出

$$
M(a,b,c)M(a',b',c')=M(a+a',b+b',c+c'+ab'),\qquad
M(a,b,c)^{-1}=M(-a,-b,ab-c).
$$

第二式两侧相乘都给出 $M(0,0,0)$。于是

$$
\begin{aligned}
\Delta(x)&=x\otimes 1+1\otimes x,\\
\Delta(y)&=y\otimes 1+1\otimes y,\\
\Delta(z)&=z\otimes 1+1\otimes z+x\otimes y,\\
\varepsilon(x)&=\varepsilon(y)=\varepsilon(z)=0,\\
S(x)&=-x,\qquad S(y)=-y,\qquad S(z)=xy-z.
\end{aligned}
$$

取 $R=k$，$M(1,0,0)M(0,1,0)=M(1,1,1)$，而反序乘积是 $M(1,1,0)$。若 $k$ 非零，两点不同。

</div>

<div data-mb-solution="ags-diagonal-torus-answer" data-mb-for="ags-diagonal-torus">

**解答 1.3。** 目标坐标环为 $A_n$，对角矩阵群的坐标环为 $T=k[t_1^{\pm1},\ldots,t_n^{\pm1}]$。对应同态 $A_n\to T$ 送 $x_{ii}$ 到 $t_i$，送 $x_{ij}$（$i\ne j$）到 $0$，送 $w$ 到 $(t_1\cdots t_n)^{-1}$。乘积 $wD$ 的像为 $1$，故同态良定义。它在点上是对角矩阵嵌入，逐项保持矩阵乘法、单位和取逆。

每个 $t_i$ 都在像中，其逆 $t_i^{-1}=(t_1\cdots t_n)^{-1}\prod_{j\ne i}t_j$ 也在像中，故同态满射。设 $J$ 为 $A_n$ 中由非对角元 $x_{ij}$ 生成的理想，则

$$
A_n/J\cong k[x_{11},\ldots,x_{nn},w]/(w x_{11}\cdots x_{nn}-1).
$$

在右侧，每个 $x_{ii}$ 都有逆 $w\prod_{j\ne i}x_{jj}$，因此 $t_i\mapsto x_{ii}$ 延伸为从 $T$ 到该商的同态。两方向在 $t_i^{\pm1}$、$x_{ii}$ 和 $w$ 上复合为恒等，故 $A_n/J\cong T$，原同态的核就是 $J$。所求闭子概形由非对角元为零给出，这也包括 $n=1$ 时空的非对角方程组。

</div>

<div data-mb-solution="ags-linear-dual-numbers-answer" data-mb-for="ags-linear-dual-numbers">

**解答 1.4。** 若矩阵模 $\eta$ 化为 $I_n$，则它唯一写成 $I_n+\eta M$，其中 $M\in M_n(k)$。这个矩阵的逆是 $I_n-\eta M$，因为 $\eta^2=0$。故核恰是这些矩阵。乘法

$$
(I_n+\eta M)(I_n+\eta N)=I_n+\eta(M+N)
$$

说明核与 $M_n(k)$ 的加法群同构。行列式的排列展开中，每个非恒等排列至少移动两个指标，相应项含至少两个非对角元，因而有因子 $\eta^2$。恒等排列的项为 $\prod_i(1+\eta M_{ii})=1+\eta\sum_i M_{ii}$。所以 $\det(I_n+\eta M)=1+\eta\operatorname{tr}M$。

</div>

<div data-mb-solution="ags-multiplicative-endomorphism-answer" data-mb-for="ags-multiplicative-endomorphism">

**解答 1.5。** 取一个非零 Laurent 多项式 $f$，记其最小和最大指数为 $l(f)$ 和 $h(f)$。由于 $k$ 是域，两个非零 Laurent 多项式相乘时最小指数相加，最大指数也相加，各自的系数都是对应的非零极端系数之积。若 $fg=1$，则

$$
\bigl(h(f)-l(f)\bigr)+\bigl(h(g)-l(g)\bigr)=0.
$$

两个宽度都非负，所以都为零。因而单位恰为单项式 $ct^d$，其中 $c\ne0$、$d\in\mathbb Z$。第一章命题 1.1 说明，自态射由坐标同态 $k[t,t^{-1}]\to k[t,t^{-1}]$ 确定，$t$ 必须映到单位 $ct^d$。保持群单位要求余单位在该像上的值等于原值 $1$，即 $c=1$。反过来，对任意整数 $d$，$z\mapsto z^d$ 在交换代数的单位群上是群同态，包括 $d<0$ 时用逆元定义的幂，并与换系数相容。它在通用点上取值 $t^d$，故不同的 $d$ 得到不同态射。

</div>

## 第二章　群概形的核与非约化纤维

<div data-mb-solution="ags-determinant-kernel-answer" data-mb-for="ags-determinant-kernel">

**解答 2.1。** 行列式在所有交换测试代数上保持乘法、单位和取逆，所以给出群概形态射，其坐标同态将 $\mathbb G_{\mathrm m}$ 的坐标 $t$ 送到 $D$。余单位 $t\mapsto 1$ 的核为 $(t-1)$，因此定理 2.1 给出核的坐标环 $A_n/(D-1)$。在这个商中 $wD=1$ 变成 $w=1$，得到

$$
A_n/(D-1)\cong k[x_{ij}\mid 1\leq i,j\leq n]/(\det X-1).
$$

逆向同构将每个 $x_{ij}$ 送到它的类，正向同构把 $w$ 送到 $1$，故消去 $w$ 没有丢失方程。任意基变换 $k\to k'$ 后，命题 2.2 仍给出在 $k'[x_{ij}]$ 中除以 $(\det X-1)$。同一方程在每个测试代数上仍表示行列式等于 $1$ 的矩阵。

</div>

<div data-mb-solution="ags-additive-frobenius-answer" data-mb-for="ags-additive-frobenius">

**解答 2.2。** 在每个交换 $k$-代数 $R$ 上，二项式公式给 $(z_1+z_2)^p=z_1^p+z_2^p$，且取幂与换系数相容。因此得到群概形态射，其坐标映射为 $t\mapsto t^p$。加法群的单位由 $t=0$ 给出，故核 $\alpha_p$ 的坐标环为 $A=k[s]/(s^p)$，余乘法是 $\Delta(s)=s\otimes 1+1\otimes s$。第二章给出的 $t=1+s$ 将 $\mu_p$ 的坐标环也识别为 $k[s]/(s^p)$，因此这两个群概形的底层概形同构。

设有群概形态射 $\alpha_p\to\mu_p$，令 $a\in A$ 为其坐标同态下 $t$ 的像。由 $\Delta_{\mu_p}(t)=t\otimes t$ 与 $\varepsilon_{\mu_p}(t)=1$，有 $\Delta(a)=a\otimes a$ 及 $\varepsilon_A(a)=1$。将 $A\otimes A$ 写成 $k[x,y]/(x^p,y^p)$，这个条件为 $a(x+y)=a(x)a(y)$。若 $a(s)$ 有最高正次数 $d<p$，最高项系数为 $c_d\ne0$，则右边的 $x^d y^d$ 项系数为 $c_d^2\ne0$。该单项式在商环中仍非零。左边各项的总次数至多为 $d$，所以这一项系数为零，矛盾。故 $a$ 是常数，余单位条件迫使 $a=1$。所以每个这种群态射都经单位分解。$\alpha_p$ 在 $k[\eta]/(\eta^2)$ 上有非零点 $\eta$，单位态射无法给出群概形同构。

</div>

<div data-mb-solution="ags-square-kernel-specialization-answer" data-mb-for="ags-square-kernel-specialization">

**解答 2.3。** $\mathbb Z[t]/(t^2-1)$ 的 $\mathbb Z$-基是 $1,t$。基变换到 $\mathbb Q$ 得 $\mathbb Q[t]/((t-1)(t+1))$，两个一次因子互素，所以坐标环同构于 $\mathbb Q\times\mathbb Q$，为约化环。其 $\mathbb Q$-点群是 $\{1,-1\}$，以乘法为群律。基变换到 $\mathbb F_2$ 得 $\mathbb F_2[t]/((t-1)^2)$。置 $s=t-1$ 后为 $\mathbb F_2[s]/(s^2)$，有非零平方零元 $s$，故不是约化环。底域中满足 $t^2=1$ 的只有 $t=1$，其 $\mathbb F_2$-点群为平凡群。

</div>

<div data-mb-solution="ags-dual-number-roots-answer" data-mb-for="ags-dual-number-roots">

**解答 2.4。** $u+b\eta$ 是单位恰当 $u\ne0$。必要性可沿 $R\to k$ 取像，充分性来自 $u(1+v\eta)$ 的逆 $u^{-1}(1-v\eta)$，其中 $v=u^{-1}b$。由 $\eta^2=0$，

$$
\bigl(u(1+v\eta)\bigr)^m=u^m(1+mv\eta).
$$

故要求 $u^m=1$ 且 $mv=0$。若 $m$ 在域 $k$ 中非零，则 $v=0$，降到 $k$ 给出 $\mu_m(R)\cong\mu_m(k)$。若 $m$ 在 $k$ 中为零，则任意 $v\in k$ 都允许。因为

$$
u(1+v\eta)\,u'(1+v'\eta)=uu'\bigl(1+(v+v')\eta\bigr),
$$

后一种情形的群同构为 $\mu_m(R)\cong\mu_m(k)\times(k,+)$，两个因子分别取原来的乘法与加法。

</div>

<div data-mb-solution="ags-constant-cube-roots-answer" data-mb-for="ags-constant-cube-roots">

**解答 2.5。** 在 $\mathbb R$ 中，$t^3-1=(t-1)(t^2+t+1)$，而 $t^2+t+1=(t+\tfrac12)^2+\tfrac34>0$，故 $\mu_3(\mathbb R)$ 只有单位。常值群概形的实点群是 $\mathbb Z/3\mathbb Z$，有三个点。群概形若同构，实点群也会同构，所以这两个实群概形不同构。

在 $\mathbb C$ 中，取 $\zeta=(-1+i\sqrt 3)/2$。三次方程的根为 $1,\zeta,\zeta^2$，互不相同，且 $\zeta^i\zeta^j=\zeta^{i+j}$，指数按模 $3$ 计算。由中国剩余定理，映射

$$
\mathbb C[t]/(t^3-1)\longrightarrow \mathbb C^{\mathbb Z/3\mathbb Z},
\qquad f\longmapsto\bigl(i\longmapsto f(\zeta^i)\bigr)
$$

为代数同构。由于 $\Delta(t)=t\otimes t$，余乘后在 $(i,j)$ 上的值为 $f(\zeta^i\zeta^j)=f(\zeta^{i+j})$，与常值群的余乘相同。在 $i=0$ 的取值给余单位，指数变号给反极，故这是 Hopf 代数同构，进而给出基变换后的群概形同构。在 $\mathbb C\times\mathbb C$ 上，单位根条件在两坐标分别成立，所以 $\mu_3$ 一共有 $3\cdot 3=9$ 个点。常值群也有 $9$ 个点，每个分量可独立选择一个群元素。

</div>

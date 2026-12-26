# 第一百二十四章　有限迹的 Lp 插值怎样从两个端点控制中间范数

如果一张线性映射在迹范数和算子范数下都收缩，我们自然希望它在所有介于两者之间的可积范数下也收缩。然而只知道 $\|x\|_1$ 和 $\|x\|_\infty$ 的大小，并不能直接将映射后的中间范数同原输入的中间范数比较。真正需要的是一个关于映射的插值定理。本章使用前两章已经建立的迹 Hölder 与对偶公式，在任意有限迹 von Neumann 代数之间证明非交换的三线上界。然后对含幺保迹完全正映射验证两个端点的收缩性，得到从 $L^1$ 到 $L^\infty$ 的统一收缩结论。这也是矩阵信道与条件期望具有稳定范数行为的一个重要原因。

## 124.1　插值指数和三线函数

设 $(M,\tau),(N,\sigma)$ 为具有忠实正规迹态的非零 von Neumann 代数，$T:M\to N$ 为复线性映射。给定指数 $p_0,p_1,q_0,q_1\in[1,\infty]$，以及 $0<\theta<1$，定义
$$
\frac1{p_\theta}=\frac{1-\theta}{p_0}+\frac{\theta}{p_1},
\qquad
\frac1{q_\theta}=\frac{1-\theta}{q_0}+\frac{\theta}{q_1}.
$$
约定 $1/\infty=0$。对 $q_j$ 的共轭指数记 $q_j'$，同样 $1/q_j+1/q_j'=1$。于是
$$
\frac1{q_\theta'}=\frac{1-\theta}{q_0'}+\frac{\theta}{q_1'}.
$$
这说明输出空间的对偶指数也沿相同的倒数线段插值。

**引理 124.1（三线上界）。** 若复函数 $f$ 在闭条带 $0\le\operatorname{Re}z\le1$ 上有界连续、内部全纯，并满足
$$
|f(it)|\le C_0,\qquad |f(1+it)|\le C_1\quad(t\in\mathbb R),
$$
其中 $C_0,C_1>0$，则 $|f(\theta)|\le C_0^{1-\theta}C_1^\theta$。

**证明。** 令 $g(z)=f(z)C_0^{z-1}C_1^{-z}$，标量正数的幂通过实对数定义。因实部处于紧区间，额外因子模有统一界，因此 $g$ 仍在条带上有界，其两边界模不超过一。引理 122.2 给 $|g(\theta)|\le1$，还原得结论。证毕。

这里已经包含了无限条带的最大模处理，后续只需构造合适的有界全纯函数，并分别估计两条边界。

## 124.2　有限迹非交换插值定理

**定理 124.2（线性映射的 Lp 插值）。** 若 $T:M\to N$ 满足
$$
\|T(a)\|_{q_j,\sigma}\le C_j\|a\|_{p_j,\tau},\qquad a\in M,\ j=0,1,
$$
其中 $C_j$ 有限非负，则
$$
\|T(a)\|_{q_\theta,\sigma}\le C_0^{1-\theta}C_1^\theta
\|a\|_{p_\theta,\tau}\qquad(a\in M).
\tag{124.1}
$$
因此 $T$ 延拓为相应完成空间间的有界映射，保留此范数界。

**证明。** 若某个 $C_j=0$，该端点范数的忠实性使 $T=0$，结论平凡。以下设 $C_0,C_1>0$。由齐次性，只需考虑 $\|a\|_{p_\theta,\tau}=1$，以及试探元 $b\in N$ 满足 $\|b\|_{q_\theta',\sigma}=1$（零元可略）。目标是证明 $|\sigma(bT(a))|\le C_0^{1-\theta}C_1^\theta$；由于取星是等距，对全部 $b$ 取上确界即给定理 122.4 的对偶公式。

若 $p_\theta<\infty$，取极分解 $a=u|a|$，对 $\varepsilon>0$ 置
$$
A_\varepsilon=(|a|+\varepsilon1)/\big\||a|+\varepsilon1\big\|_{p_\theta,\tau},
\qquad
a_z=u A_\varepsilon^{\alpha(z)},\qquad
\alpha(z)=p_\theta\left((1-z)/p_0+z/p_1\right).
$$
这里正可逆 $A_\varepsilon$ 的 $p_\theta$ 范数为一，$\alpha(\theta)=1$，故 $a_\theta$ 随 $\varepsilon\downarrow0$ 在算子范数中趋向 $a$。当 $p_j<\infty$，在边界 $z=j+it$ 时，$\operatorname{Re}\alpha(z)=p_\theta/p_j$，所以
$$
\|a_{j+it}\|_{p_j,\tau}\le
\|A_\varepsilon^{p_\theta/p_j}\|_{p_j,\tau}=1,
$$
因为 $u$ 为收缩且纯虚复幂为幺正，乘积 Hölder 的无穷指数端点给所需乘法界。若 $p_j=\infty$，实部为零，故算子范数不超过一，同样得到端点估计。若 $p_\theta=\infty$，两个端点必同时为无穷；此时直接定义整常函数 $a_z=a$，无需使用含无穷系数的幂指数公式。

对于 $b$，若 $q_\theta'<\infty$，用它的极分解 $b=v|b|$ 并置
$$
B_\varepsilon=(|b|+\varepsilon1)/\big\||b|+\varepsilon1\big\|_{q_\theta',\sigma},
\qquad
b_z=v B_\varepsilon^{\gamma(z)},\qquad
\gamma(z)=q_\theta'\left((1-z)/q_0'+z/q_1'\right).
$$
同理 $b_\theta\to b$ 在算子范数中，且 $\|b_{j+it}\|_{q_j',\sigma}\le1$。若 $q_\theta'=\infty$，直接用常函数 $b_z=b$，两端共轭指数皆为无穷。

令 $f(z)=\sigma(b_zT(a_z))$。它确为全纯函数，尽管我们没有假设 $T$ 在算子范数间有界：端点零的有界性使 $T$ 连续延拓为 $L^{p_0}(M,\tau)\to L^{q_0}(N,\sigma)$；$a_z$、$b_z$ 的算子范数解析性蕴含相应 $L^{p_0}$、$L^{q_0'}$ 范数解析性，迹配对在这两个完成空间上是连续双线性型（此处用无星的配对）。故 $f$ 全纯。对闭条带，$a_z,b_z$ 的算子范数各由其指数实部在紧区间上控制；再用端点零的映射界及迹 Hölder，$f$ 在条带上有界。

两条边界上，
$$
|f(j+it)|\le\|b_{j+it}\|_{q_j',\sigma}\|T(a_{j+it})\|_{q_j,\sigma}
\le C_j\|a_{j+it}\|_{p_j,\tau}\le C_j.
$$
三线上界给 $|f(\theta)|\le C_0^{1-\theta}C_1^\theta$。令 $\varepsilon\downarrow0$，$a_\theta\to a,b_\theta\to b$ 在算子范数中，故分别也在 $L^{p_0}$ 和 $L^{q_0'}$ 中；使用端点零的连续性与迹配对得到
$$
|\sigma(bT(a))|\le C_0^{1-\theta}C_1^\theta.
$$
取对偶上确界并恢复原输入范数即得 (124.1)。在相应完成空间中延拓是普通有界线性映射的连续延拓。证毕。

这个证明不需要事先把 $(L^p)^*$ 与整个 $L^{p'}$ 识别，只用有界代数元素上的精确试探公式。另外，若 $T$ 只在两个端点严格控制而不在算子范数间有界，解析函数的定义仍由完成空间配对保证，不应跳过这一步。

## 124.3　正块估计与迹范数收缩

下面考虑含幺完全正、保迹映射 $\Phi:M\to N$，即 $\Phi(1)=1$、$\sigma(\Phi(x))=\tau(x)$。含幺完全正性已由 Stinespring 公式给出 $\|\Phi(x)\|\le\|x\|$。为了获得另一端点，我们用正块矩阵控制非自伴元的迹范数。

**引理 124.3（正块的迹范数控制）。** 若
$$
\begin{pmatrix}a&y\\y^*&b\end{pmatrix}\ge0
\quad\text{于 }M_2(N),
$$
则 $2\|y\|_{1,\sigma}\le\sigma(a)+\sigma(b)$。

**证明。** 对 $y=w|y|$ 的极分解，令柱矩阵 $L=\binom{w}{-1}$。正性给
$$
L^*\begin{pmatrix}a&y\\y^*&b\end{pmatrix}L
=w^*aw-w^*y-y^*w+b\ge0.
$$
因为 $w^*y=y^*w=|y|$，取迹并用 $\sigma(w^*aw)=\sigma(a^{1/2}ww^*a^{1/2})\le\sigma(a)$（$a\ge0,ww^*\le1$），得到所需不等式。证毕。

**定理 124.4（保迹量子信道的 Lp 收缩）。** 对上述 $\Phi$，每个 $1\le p\le\infty$ 都有
$$
\|\Phi(x)\|_{p,\sigma}\le\|x\|_{p,\tau}.
$$
因此它在各个完成空间中连续收缩。

**证明。** 对任意 $x=u|x|$，有 $|x^*|=u|x|u^*$，且
$$
\begin{pmatrix}|x^*|&x\\x^*&|x|\end{pmatrix}
=\begin{pmatrix}u\\1\end{pmatrix}|x|\begin{pmatrix}u^*&1\end{pmatrix}\ge0.
$$
二阶正性使逐块应用 $\Phi$ 后仍为正。引理 124.3 给
$$
2\|\Phi(x)\|_{1,\sigma}\le\sigma(\Phi(|x^*|))+\sigma(\Phi(|x|))
=\tau(|x^*|)+\tau(|x|)=2\|x\|_{1,\tau}.
$$
这证明 $L^1$ 端点收缩，不需要假设 $\Phi(x)$ 的绝对值等于 $\Phi(|x|)$。$L^\infty$ 端点已由含幺完全正性得到。对 $1<p<\infty$，用定理 124.2 在端点 $(p_0,q_0)=(1,1)$ 和 $(p_1,q_1)=(\infty,\infty)$ 间插值，取 $\theta=1-1/p$，常数均为一，给出结论。完成空间的延拓包含在定理 124.2 中。证毕。

这个结论依赖两项独立事实：含幺带来算子范数收缩，保迹结合二阶正性带来迹范数收缩。一般完全正却非保迹、非含幺的映射未必有这样的统一收缩性。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十四章)

<div data-mb-exercise="ch124-ex01">

**练习 124.1（插值的具体指数）。** 取 $(p_0,q_0)=(1,2)$、$(p_1,q_1)=(4,\infty)$、$\theta=1/2$。求 $p_\theta,q_\theta,q_\theta'$ 及端点常数 $C_0=2,C_1=8$ 时中间映射的范数上界。

</div>

<div data-mb-exercise="ch124-ex02">

**练习 124.2（输出端点的共轭指数）。** 在定理 124.2 中，若 $q_\theta'=\infty$，证明两个 $q_j$ 必为一，并解释为什么试探函数 $b_z$ 可以直接取常数；同理说明 $p_\theta=\infty$ 的输入处理。

</div>

<div data-mb-exercise="ch124-ex03">

**练习 124.3（正块估计的取等例）。** 在 $N=M_2$ 上取归一迹，令 $y=E_{12}$。求 $|y|,|y^*|$，验证用 $a=|y^*|,b=|y|$ 得到的正块在引理 124.3 的迹界中取等。

</div>

<div data-mb-exercise="ch124-ex04">

**练习 124.4（去掉保迹条件的代价）。** 在 $M_2$ 的归一迹下定义 $\Phi(x)=x_{11}I$。证明它含幺完全正但不保迹，并给出某个 $x$ 使 $\|\Phi(x)\|_p>\|x\|_p$ 对每个有限 $p$ 成立。

</div>

<div data-mb-exercise="ch124-ex05">

**练习 124.5（保迹而不含幺）。** 用矩阵单位构造 $\Psi(x)=\operatorname{Tr}(x)E_{11}$ 于 $M_2$（公式中 $\operatorname{Tr}$ 未归一化）。证明它保归一迹、完全正但不含幺，并给出算子范数不收缩的输入。

</div>

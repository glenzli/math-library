# 第五十七章　热流的熵功率为什么以越来越小的斜率增加

上一章将正热流的对数导数表示为归一化初始质量的均值和方差，得到了逐点的微分 Harnack 不等式。如果将这些导数在整个空间对热流密度积分，可以观察另一种扩散现象：热流使空间概率分布逐渐摊开，微分熵增加，而度量对数密度梯度的 Fisher 信息下降。本章在紧支撑概率测度生成的欧氏热流上严格计算两个量的导数，控制空间无穷远的分部积分，再将它们组合成尺度量熵功率。最后证明熵功率关于时间凹，明确高斯情形的等号和扩散尺度的上下界。

## 57.1 正规化热流及积分合法性

设 $\mu$ 为 $\mathbb R^d$ 上支撑于闭球 $B(0,R)$ 的 Borel 概率测度，定义概率密度
$$
 p(t,x)=(G_t*\mu)(x)>0,\qquad t>0.
$$
记 $\phi=\log p$，定义微分熵、Fisher 信息和熵功率
$$
 \begin{aligned}
 H(t)&=-\int_{\mathbb R^d}p\log p\,dx,\\
 \mathcal I(t)&=\int_{\mathbb R^d}p|\nabla\phi|^2\,dx,\\
 N(t)&=(2\pi e)^{-1}\exp(2H(t)/d).
 \end{aligned}
$$
这里 $H$ 使用自然对数。微分熵随尺度变化，可以为负；$N$ 为严格正的长度平方量纲。归一化选择使中心为零、每坐标方差为 $\sigma^2$ 的各向同性高斯分布的熵功率正好是 $\sigma^2$。

**引理 57.1（适用于微分与分部积分的衰减）。** 在任意紧时间区间 $0<s\le t\le T<\infty$ 上，$p$ 具有高斯型上衰减，并且 $\log p$ 及其任意固定阶的空间与时间导数具有至多多项式增长。故本章对熵、Fisher 信息的一、二次微分和分部积分均可使用整空间积分而无边界余项。

**证明。** 由 $|x-y|\le|x|+R$ 与 $|x-y|\ge(|x|-R)_+$ 得
$$
 (4\pi t)^{-d/2}e^{-(|x|+R)^2/(4t)}
 \le p(t,x)\le (4\pi t)^{-d/2}e^{-(|x|-R)_+^2/(4t)}.
$$
所以 $\log p$ 的绝对值至多按 $1+|x|^2$ 增长。在固定时间区间内，每个指定的热核导数均等于热核乘以关于 $x-y$ 的多项式，其系数在时间区间内有界。将导数在 $\mu$ 下积分再除以 $p$，就是对该多项式作归一化概率平均；因 $|y|\le R$，它受关于 $|x|+R$ 的多项式控制。对 $\log p$ 任意有限阶的导数都是这些比值的有限个组合，故仍有多项式增长。于是被积式及本章所需时间导数均由高斯衰减与多项式的乘积一致控制，可支配收敛求导。分部积分可先乘上支撑在半径 $2L$ 球内、在半径 $L$ 内等于一的光滑截断，所有新边界项都受高斯尾部乘多项式控制，令 $L\to\infty$ 即消失。证毕。

## 57.2 de Bruijn 恒等式与 Fisher 信息耗散

**命题 57.2（熵的时间导数）。** 在上述热流上，
$$
 H'(t)=\mathcal I(t). \tag{57.1}
$$

**证明。** $\partial_tp=\Delta p$，且 $\int p=1$ 对时间恒定。由引理合法求导及分部积分，
$$
 H'(t)=-\int(1+\log p)\Delta p\,dx
 =\int\nabla\log p\cdot\nabla p\,dx
 =\int p|\nabla\phi|^2\,dx .
$$
即得恒等式。证毕。

**定理 57.3（Fisher 信息的精确耗散）。**
$$
 \mathcal I'(t)=-2\int_{\mathbb R^d}p(t,x)\|D^2\phi(t,x)\|_{\mathrm F}^2\,dx. \tag{57.2}
$$

**证明。** 由热方程及 $p=e^\phi$，
$$
 \partial_t\phi=\Delta\phi+|\nabla\phi|^2.
$$
逐项求导，
$$
 \mathcal I'=\int(\Delta p)|\nabla\phi|^2+
 2\int p\nabla\phi\cdot\nabla(\Delta\phi+|\nabla\phi|^2).
$$
两次分部积分将第一项写为 $\int p\Delta|\nabla\phi|^2$。直接微分平方梯度给欧氏 Bochner 恒等式
$$
 \Delta|\nabla\phi|^2=2\|D^2\phi\|_{\mathrm F}^2+
 2\nabla\phi\cdot\nabla\Delta\phi.
$$
令 $A=\int p\|D^2\phi\|_{\mathrm F}^2$、$B=\int p\nabla\phi\cdot\nabla\Delta\phi$、$C=\int p\sum_{i,j}\phi_i\phi_j\phi_{ij}$。由于 $\nabla\phi\cdot\nabla|\nabla\phi|^2=2\sum_{i,j}\phi_i\phi_j\phi_{ij}$，上面给
$$
 \mathcal I'=2A+4B+4C.
$$
另一方面对每个 Hessian 项分部积分，并用 $\partial_jp=p\phi_j$，
$$
 \begin{aligned}
 A&=\sum_{i,j}\int p\,\phi_{ij}\partial_j\phi_i\\
 &=-\sum_{i,j}\int p\,\phi_i\partial_j\phi_{ij}
   -\sum_{i,j}\int p\,\phi_i\phi_j\phi_{ij}\\
 &=-B-C.
 \end{aligned}
$$
合并即得 $\mathcal I'=-2A$。引理保证这里的所有积分和分部积分都有限且合法。证毕。

因而熵增加率非负而其增加率随时间衰减。耗散正是对数密度二阶空间变化的积分，并非仅由原密度的 Hessian 大小决定。

## 57.3 熵功率的凹性及等号

**定理 57.4（熵功率凹性）。** 对每个 $t>0$，
$$
 \mathcal I'(t)\le-\frac2d\mathcal I(t)^2,\qquad
 N''(t)\le0. \tag{57.3}
$$
若某个 $t>0$ 达到凹性等号，则该时刻密度为各向同性高斯。对本章的紧支撑初始测度类，等号进一步等价于初始测度是单点质量。

**证明。** 对实对称矩阵，Frobenius 范数满足 $\|B\|_{\mathrm F}^2\ge(\operatorname{tr}B)^2/d$，等号当且仅当 $B$ 是标量矩阵。对 $D^2\phi$ 使用它，再对概率密度 $p$ 应用 Jensen 不等式，
$$
 \int p\|D^2\phi\|_{\mathrm F}^2
 \ge \frac1d\int p(\Delta\phi)^2
 \ge\frac1d\left(\int p\Delta\phi\right)^2.
$$
分部积分给 $\int p\Delta\phi=-\int p|\nabla\phi|^2=-\mathcal I$，结合 (57.2) 得第一式。再微分熵功率，由 (57.1) 得
$$
 N'=\frac2dN\mathcal I,\qquad
 N''=\frac2dN\left(\mathcal I'+\frac2d\mathcal I^2\right)\le0.
$$
若等号成立，因为 $p>0$ 且 Hessian 连续，两个不等式的等号判据给 $D^2\phi(x)=c I_d$ 对所有 $x$ 成立，其中 $c$ 是同一常数（由 Jensen 等号得迹为常数）。于是 $\phi(x)=c|x|^2/2+v^\top x+b$。概率密度可积迫使 $c<0$，完成各向同性高斯判定。

进一步本章的初始测度支撑有界；引理的上下高斯界说明固定 $t$ 时，当 $|x|\to\infty$，
$$
 \log p(t,x)=-\frac{|x|^2}{4t}+O(|x|+1).
$$
因此若 $p(t,\cdot)$ 为各向同性高斯，其方差参数必须是 $2t$。取独立随机向量 $Y$ 服从 $\mu$、$Z$ 服从方差 $2tI_d$ 的中心高斯，$Y+Z$ 的密度恰为 $p(t,\cdot)$。协方差相加给 $\operatorname{Cov}(Y+Z)=\operatorname{Cov}(Y)+2tI_d$。既然左端已知为 $2tI_d$，则 $\operatorname{Cov}(Y)=0$，$Y$ 几乎处处为常数。反过来单点初始质量生成精确高斯，直接计算熵功率 $N(t)=2t$，故处处等号。证毕。

## 57.4 斜率、尺度上下界与信息的反比衰减

由 (57.3) 可进一步读出 Fisher 信息的衰减。因为 $\mathcal I>0$（否则 $\phi$ 为常数且 $p$ 无法在整个空间归一化），对 $s<t$，
$$
 \frac1{\mathcal I(t)}-\frac1{\mathcal I(s)}
 =\int_s^t-\frac{\mathcal I'(r)}{\mathcal I(r)^2}\,dr
 \ge\frac{2(t-s)}d .
$$

**推论 57.5（初始方差与熵功率的双边界）。** 记初始质量的均值为 $a$，每维平均方差为 $\tau^2=d^{-1}\int|y-a|^2\,d\mu(y)$。则
$$
 2t\le N(t)\le2t+\tau^2,\qquad N'(t)\ge2.
$$

**证明。** 对任意 $x$，$p(t,x)$ 是 $G_t(x-y)$ 关于概率测度 $\mu$ 的平均值。函数 $v\mapsto-v\log v$ 为凹函数，Jensen 后对空间积分，得 $H(p_t)\ge H(G_t)$（平移不改变熵）。换序合法性由引理的高斯界及紧支撑确保，故 $N(t)\ge2t$。

另一方面 $p_t$ 的均值为 $a$，总方差为 $d(2t+\tau^2)$，由卷积的独立变量表示得到。取同中心、每维方差 $v=2t+\tau^2$ 的高斯密度 $g$，使用相对熵非负性
$$
 0\le\int p\log(p/g)\,dx,
$$
该不等式可由 $\log z\le z-1$ 对 $z=g/p$ 积分得到。由于 $\log g=-\frac d2\log(2\pi v)-|x-a|^2/(2v)$，代入已知二阶矩给
$$
 H(p_t)\le\frac d2\log(2\pi ev),
$$
从而 $N(t)\le v$。因此 $N(t)/t\to2$ 当 $t\to\infty$。对于可微凹函数，后续割线斜率不超过当前导数，即 $N'(s)\ge(N(t)-N(s))/(t-s)$ 对 $t>s$ 成立。令 $t\to\infty$ 得 $N'(s)\ge2$。证毕。

所以熵功率是凹而非凸的尺度量，其单调递减的斜率从上方逼近二，否则若极限大于二便与线性上界矛盾；它的尺度单位与方差一致。由上下界还知 $N(t)-2t$ 非减且有界。初始测度若是单点，该余量处处为零。

## 习题

<div data-mb-exercise="ch57-ex01">

**57.1** 对初始单点质量，计算 $H(t),\mathcal I(t),N(t)$，直接验证 (57.1)–(57.3)。

</div>

<div data-mb-exercise="ch57-ex02">

**57.2** 设 $d=3$、$\mathcal I(s)=6$。由 Fisher 反比衰减式估计 $\mathcal I(s+1)$，并核对常数。

</div>

<div data-mb-exercise="ch57-ex03">

**57.3** 在一维取初始概率测度 $\mu=\tfrac12(\delta_{-2}+\delta_2)$。求熵功率上下界，证明 $N'(t)>2$ 对所有 $t>0$ 成立。

</div>

<div data-mb-exercise="ch57-ex04">

**57.4** 为核对 (57.2)，允许直接取一个各向异性高斯密度，使某时刻的 $D^2\log p$ 处处为常数对角矩阵 $\operatorname{diag}(-a_1,\ldots,-a_d)$，其中 $a_i>0$。计算 $\mathcal I$ 及 (57.2) 的耗散量，并说明何时 (57.3) 第一条达到等号。

</div>

<div data-mb-exercise="ch57-ex05">

**57.5** 对任意本章的非退化紧支撑初始概率测度，由 Jensen 和相对熵估计推出 $N(t)-2t$ 的极限存在并有界。能否仅凭这些界认定该极限必为初始平均方差 $\tau^2$？

</div>

[本章习题解答](SOLUTIONS.md#第五十七章)

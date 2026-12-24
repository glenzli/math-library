# 第二十七章　先拟合正态参数，检验的参考分布为何改变

拿同一份样本先估正态均值与方差，再问曲线距拟合正态有多远，会比和一个预先给定的曲线相比较更贴合。这个贴合作用在大样本中仍然与经验曲线的随机误差同阶，不能靠样本已经很多就忽略。本章把均值和尺度消去的两个方向算清楚，然后利用正态位置—尺度族的对称性，给出不必依靠大样本表的重拟合模拟校准。

## 27.1　在拟合后的概率刻度上比较

设 $Y_i$ 独立服从 $N(\mu,\sigma^2)$，$\mu,\sigma^2$ 均未知，$\sigma>0$。取 $\widehat\mu=\overline Y$、$\widehat\sigma^2=n^{-1}\sum_i(Y_i-\overline Y)^2$，$n\ge2$，原假设下后者几乎处处正。用 $\widehat F(x)=\Phi((x-\widehat\mu)/\widehat\sigma)$ 代替[上一章](26_cvm_and_anderson_darling_empirical_bridge.md)的 $F$，记 $x_u=\Phi^{-1}(u)$，则
$$
C_n^{\mathrm{fit}}=n\int(F_n-\widehat F)^2\,d\widehat F=\int_0^1 H_n(u)^2\,du,\quad
H_n(u)=\sqrt n[F_n(\widehat\mu+\widehat\sigma x_u)-u].
\tag{27.1}
$$
两端的过程值补为零。写 $Z_i=(Y_i-\mu)/\sigma$、$U_i=\Phi(Z_i)$，并令 $B_n$ 为这些 $U_i$ 的经验桥。定义
$$
Z_{1,n}=n^{-1/2}\sum_i Z_i,\qquad
Z_{2,n}=(2n)^{-1/2}\sum_i(Z_i^2-1),\qquad
a_1(u)=\varphi(x_u),\quad a_2(u)=x_u\varphi(x_u)/\sqrt2,
$$
其中 $\varphi$ 是标准正态密度，两个 $a_j$ 在端点用连续延拓取零。

**引理 27.1（拟合曲线的一阶展开）。** 在正态原假设下，
$$
\sup_{0\le u\le1}|H_n(u)-B_n(u)-a_1(u)Z_{1,n}-a_2(u)Z_{2,n}|
\ \longrightarrow\ 0\qquad\text{依概率}.
\tag{27.2}
$$

**证明。** 令 $\delta_1=(\widehat\mu-\mu)/\sigma$、$\delta_2=\widehat\sigma/\sigma-1$。有 $\sqrt n\delta_1=Z_{1,n}$，而 $\widehat\sigma^2/\sigma^2=n^{-1}\sum_i Z_i^2-\overline Z^2$，经平方根展开得 $\sqrt n\delta_2=Z_{2,n}/\sqrt2+o_{\mathbb P}(1)$。若 $v_n(u)=\Phi(\delta_1+(1+\delta_2)x_u)$，则 $H_n(u)=B_n(v_n(u))+\sqrt n[v_n(u)-u]$。在 $|\delta_1|<1,|\delta_2|<1/2$ 的固定邻域，$\Phi(\delta_1+(1+\delta_2)x)$ 对两参数的一阶、二阶导数在全实线 $x$ 上都有共同有限界：这些导数是有界度数的 $x$ 多项式乘平移并缩放的高斯密度或其导数。故 $v_n(u)-u$ 的线性项是 $\varphi(x_u)(\delta_1+x_u\delta_2)$，余项统一为 $O(\delta_1^2+\delta_2^2)$。特别地 $\sup_u|v_n(u)-u|\to0$ 依概率，经验桥因过程极限连续而渐近等度连续，于是 $B_n(v_n(u))-B_n(u)$ 在统一范数下趋零。结合两参数展开便得到 (27.2)。

## 27.2　两个被用来拟合的随机方向，从协方差里消失

**定理 27.2（拟合正态的投影桥）。** $H_n$ 弱收敛到中心高斯过程 $H$，其协方差为
$$
K_{\mathrm{fit}}(u,v)=\min(u,v)-uv-a_1(u)a_1(v)-a_2(u)a_2(v).
\tag{27.3}
$$
因此 $C_n^{\mathrm{fit}}\Rightarrow\int_0^1 H(u)^2\,du$；极限均值为 $1/6-7/(12\pi\sqrt3)$，而不是简单原假设的 $1/6$。

**证明。** $(B_n,Z_{1,n},Z_{2,n})$ 由经验桥紧性、两标量的紧性以及对任意有限多个 $u$ 的多维中心极限定理，得到联合高斯极限 $(B,Z_1,Z_2)$；因为 $B$ 连续，有限维协方差定出过程律。标准正态的一、二阶中心得分正交，故 $Z_1,Z_2$ 是彼此独立的标准正态。固定 $u$，和 $B(u)$ 的协方差分别为 $\int_{-\infty}^{x_u}z\varphi(z)\,dz=-a_1(u)$、$\frac1{\sqrt2}\int_{-\infty}^{x_u}(z^2-1)\varphi(z)\,dz=-a_2(u)$。把 (27.2) 的极限写成 $H=B+a_1 Z_1+a_2 Z_2$，这些负交叉项与正方差项相加给 (27.3)；$H$ 也与 $Z_1,Z_2$ 独立。平方积分的连续映射给第一结论。对角积分得到期望，换元 $u=\Phi(x)$，有 $\int_0^1a_1^2\,du=\int\varphi(x)^3\,dx=1/(2\pi\sqrt3)$，$\int_0^1 a_2^2\,du$ 是其 $1/6$，因为归一化后的 $\varphi^3$ 是方差 $1/3$ 的正态密度。故所减总量为 $7/(12\pi\sqrt3)$。

## 27.3　重拟合可以给有限样本的模拟秩

对任意确定 $a\in\mathbb R,b>0$，把整批 $Y_i$ 变成 $a+bY_i$，则拟合均值变成 $a+b\widehat\mu$、尺度变成 $b\widehat\sigma$，所以拟合后的概率刻度 $\Phi((Y_i-\widehat\mu)/\widehat\sigma)$ 逐条不变。由 (26.2) 的第一式，拟合 CvM 统计量完全由这些概率刻度决定。故在正态原假设下，其**有限样本**分布与从 $N(0,1)$ 抽 $n$ 条、再在每份模拟数据里重新拟合均值和尺度后所得的一样。

模拟 $M$ 份独立参考样本，并逐份重复拟合。若观测和模拟统计量分别为 $T_0,T_1,\ldots,T_M$，取
$$
p_{\mathrm{MC}}=\frac{1+\#\{j\ge1:T_j\ge T_0\}}{M+1}.
$$
在原假设下这些统计量可交换；无并列时观测的降序名次均匀，有并列时给最不利的名次（并列组最后），因此这个 $p$ 值有限样本超均匀，即 $\mathbb P(p_{\mathrm{MC}}\le\alpha)\le\alpha$。这是对样本和模拟随机性一起的保证。若模拟时没有重拟合，模拟量对应已知参数问题，连其极限均值都和 (27.3) 的不同。拟合 AD 的同样有限样本校准也可由不变性得到；但该统计量的渐近分析含奇异端点权重，不能只靠 (27.2) 的统一误差界就直接完成。

## 习题

<div data-mb-exercise="ch27-ex01">

在 $u=1/2$，求 $K_{\mathrm{fit}}(u,u)$。为什么这里估尺度的影响为零，而估均值的影响不为零？

</div>

<div data-mb-exercise="ch27-ex02">

如果原假设中尺度已知、仅拟合均值，极限协方差和拟合 CvM 的极限均值分别是什么？与两参数均拟合的情况比较。

</div>

<div data-mb-exercise="ch27-ex03">

$n=2$ 时用本章的正态均值和尺度拟合公式。在两条读数不相同的条件下，拟合后的两个概率刻度是否随机？这对有限模拟中处理并列有什么启示？

</div>

<div data-mb-exercise="ch27-ex04">

模拟 $M=99$ 份。观测统计量恰有三份模拟量严格更大、一份与它相同，求保守 $p$ 值。在无并列的情形，$p\le0.05$ 对应什么降序名次？

</div>

<div data-mb-exercise="ch27-ex05">

在校准中，先把观测读数拟合成标准化残差，对每份模拟样本却直接用已知标准正态的参考曲线、不再拟合。即便样本很大，两套参考分布是否一致？给一个具体的数学判据。

</div>

## 延伸阅读

[Durbin，《Weak convergence of the sample distribution function when parameters are estimated》](https://discovery.ucl.ac.uk/id/eprint/18447/) 研究估计参数如何改变经验分布过程的弱极限。本章用正态位置—尺度族给出显式的两个投影方向。

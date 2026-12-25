# 第三十四章　整数谱计数不仅有中心极限，单个整数的概率和较远尾部也能被定量

上一章构造了 sinc 积分谱的独立 Bernoulli 计数，并证明它在对数平方根涨落尺度下趋于 Gaussian。普通中心极限定理只给区间概率，并不能直接计算恰等于某个整数的概率；它也没有直接涵盖一个随 $c$ 增大的标准化阈值。现在利用独立 Bernoulli 乘积的特征函数衰减证明统一的局部中心极限，再用指数倾斜推导中偏差的精确二次指数率。这些结论对于由 sinc 谱生成的数学计数成立，未假定它是具体光学测量的计数机制。

## 34.1　全频率的特征函数模上界

沿用第三十三章，记 $N_c$、$S=S_c$、$D=D_c$、$\lambda_j=\lambda_j(c)$ 及中心化计数 $M=N_c-S$。设 $\varphi_M(s)=\mathbb E e^{isM}$ 为中心化特征函数。对单个 Bernoulli 变量，
$$
 |1-\lambda+\lambda e^{is}|^2
       =1-4\lambda(1-\lambda)\sin^2(s/2).
$$

**命题 34.1（计数特征函数的全频率界）。** 对任意 $s\in\mathbb R$，
$$
 |\varphi_M(s)|\le\exp[-2D\sin^2(s/2)] .
 \tag{34.1}
$$

**证明。** 中心化相位不改变模长。对每个 Bernoulli 因子，使用 $\sqrt{1-z}\le e^{-z/2}$，$0\le z\le1$，代 $z=4\lambda(1-\lambda)\sin^2(s/2)$，得模长至多 $\exp[-2\lambda(1-\lambda)\sin^2(s/2)]$。有限乘积相乘，随后由计数部分和的均方收敛取极限，即得 (34.1)。证毕。

对于谱计数，每个因子的参数可能非常接近零或一，但全体乘积的精确控制只需要总方差 $D$。当 $|s|\le\pi$，有 $|\sin(s/2)|\ge |s|/\pi$，所以在一个完整 Fourier 周期内，
$$
 |\varphi_M(s)|\le e^{-2Ds^2/\pi^2}.
 \tag{34.2}
$$
这给了傅里叶反演所需的非局部可积控制。

## 34.2　任意整数处的统一局部中心极限

写标准 Gaussian 密度为 $\varphi(x)=(2\pi)^{-1/2}e^{-x^2/2}$。

**定理 34.2（统一的局部中心极限）。** 当 $c\to\infty$，
$$
 \sup_{m\in\mathbb Z}
 \left|\sqrt{D_c}\Pr(N_c=m)
        -\varphi\left(\frac{m-S_c}{\sqrt{D_c}}\right)\right|
 \longrightarrow0 .
 \tag{34.3}
$$

**证明。** 因 $N_c$ 是几乎必然有限的整数随机变量，对任意整数 $m$，整周期傅里叶反演为
$$
 \Pr(N_c=m)=\frac{1}{2\pi}\int_{-\pi}^\pi
                         \mathbb E e^{is(N_c-m)}ds.
$$
可由 Fubini（被积模长一）及 $(2\pi)^{-1}\int_{-\pi}^\pi e^{is(n-m)}ds=\mathbf1_{n=m}$ 直接证明。令 $t=s\sqrt D$，便有
$$
 \sqrt D\,\Pr(N_c=m)=\frac{1}{2\pi}\int_{-\pi\sqrt D}^{\pi\sqrt D}
          e^{-it(m-S)/\sqrt D}\varphi_M(t/\sqrt D)dt.
 \tag{34.4}
$$
与标准 Gaussian 的 Fourier 反演比较，$\varphi((m-S)/\sqrt D)$ 的积分式仅需把特征函数替换为 $e^{-t^2/2}$，并扩展为整条实线积分。

令 $F_c(t)={\bf1}_{|t|\le\pi\sqrt D}\varphi_M(t/\sqrt D)$。由于 $D\to\infty$，上一章定理33.4 的特征函数证明给每个固定 $t$ 的 $F_c(t)\to e^{-t^2/2}$；又由 (34.2)，
$|F_c(t)|\le e^{-2t^2/\pi^2}$，是整条实线上可积的统一上界。所以由支配收敛 $\int_{\mathbb R}|F_c(t)-e^{-t^2/2}|dt\to0$。两条 Fourier 积分的相位模长恒一，因此对任何整数 $m$，其绝对差至多上述绝对积分除以 $2\pi$，与 $m$ 无关。取上确界即为 (34.3)。证毕。

若 $m_c$ 是与 $S_c$ 最近的一个整数，$|m_c-S_c|\le1/2$，则 (34.3) 给
$$
 \Pr(N_c=m_c)\sim\frac{1}{\sqrt{2\pi D_c}}.
 \tag{34.5}
$$
另外 (34.3) 的统一性给出最大单点质量也与这个量等价，无须先证明最可能的整数究竟等于哪个具体取整值。但式 (34.3) 是绝对误差的局部近似，并不在极端远尾处保证相对误差小，因为那里的 Gaussian 密度本身可能已极小。

## 34.3　适用于全尺度的指数尾界

中心化累积母函数记为 $G_c(s)=\log\mathbb E e^{s M}$，定义良好由第三十三章生成函数及各正实指数矩有限性保证。可进一步获得一个不依赖谱逐个位置的尾概率上界。

**命题 34.3（Bernoulli 谱计数的指数浓缩）。** 对 $z>0$，
$$
 \Pr(|M|\ge z)\le 2e^{-D H(z/D)},\qquad
 H(x)=(1+x)\log(1+x)-x\quad(x\ge0).
 \tag{34.6}
$$

**证明。** 记 $Y_j=X_j-\lambda_j$，有 $\mathbb EY_j=0$、$|Y_j|\le1$、$\mathbb E|Y_j|^\ell\le v_j$ 对整数 $\ell\ge2$（因为 $\ell\ge2$），其中 $v_j=\lambda_j(1-\lambda_j)$。所以从指数级数
$$
 \mathbb E e^{sY_j}
 \le1+v_j\sum_{\ell\ge2}\frac{|s|^\ell}{\ell!}
 =1+v_j(e^{|s|}-1-|s|).
$$
取对数并相加，得 $G_c(s)\le D(e^{|s|}-1-|s|)$。对无限求和的合法性，由第三十三章累积母函数逐项收敛的一般论证，或由所有指数矩有限支配部分计数，保证上述相加确实得到 $G_c$。因此对 $s>0$，指数 Markov 不等式给
$\Pr(M\ge z)\le\exp(-sz+D(e^s-1-s))$。取使指数最小的 $s=\log(1+z/D)>0$，整理得 $e^{-D H(z/D)}$。对 $-M$ 用同样估计，再作并集界即为 (34.6)。证毕。

当 $z/D\to0$，函数 $H(z/D)$ 的 Taylor 展开为 $(z/D)^2/2+O((z/D)^3)$，上界指数的领先项是 $-z^2/(2D)$。不过上界的领先项未必是实际概率的领先率，需进一步构造匹配的下界。

## 34.4　中偏差尺度上的精确二次指数率

设 $c\to\infty$，$a_c$ 为任意正序列，满足
$$
 a_c\longrightarrow\infty,\qquad a_c/\sqrt{D_c}\longrightarrow0.
 \tag{34.7}
$$
阈值 $a_c\sqrt{D_c}$ 比典型标准差大，但仍小于方差尺度 $D_c$。本节研究这一区间的单边尾概率。

**定理 34.4（中心化谱计数的中偏差）。** 在 (34.7) 下，
$$
 \lim_{c\to\infty}\frac1{a_c^2}
      \log\Pr(M\ge a_c\sqrt{D_c})=-\frac12,\qquad
 \lim_{c\to\infty}\frac1{a_c^2}
      \log\Pr(M\le-a_c\sqrt{D_c})=-\frac12 .
 \tag{34.8}
$$

**证明。** 首先控制小指数倾斜后的方差。对固定实 $s$，定义概率法 $\mathbb P_s$ 相对于原法的密度 $e^{sM-G_c(s)}$。所有指数矩有限，所以这是概率法；对任意有限组坐标计算其边际（将独立因子乘上其指数并归一，其余部分的期望相消），知 $\mathbb P_s$ 下 Bernoulli 试验仍独立，其成功概率为
$$
 q_j(s)=\frac{\lambda_je^s}{1-\lambda_j+\lambda_je^s}.
$$
于是和上一章一样，
$$
 G_c'(s)=\mathbb E_s M,\quad
 G_c''(s)=\operatorname{Var}_s(M)
       =\sum_jq_j(s)(1-q_j(s)).
$$
利用
$q_j(s)(1-q_j(s))/v_j=e^s/(1-\lambda_j+\lambda_je^s)^2$，分母中的线性组合介于 $\min(1,e^s)$ 与 $\max(1,e^s)$，故逐项比值在 $[e^{-|s|},e^{|s|}]$ 内。这给统一界
$$
 e^{-|s|}D\le G_c''(s)\le e^{|s|}D .
 \tag{34.9}
$$
因 $G_c(0)=G_c'(0)=0$，对 $s\to0$ 可积分得到（误差常数与 $c$ 无关）
$$
 G_c'(s)=Ds+O(Ds|s|),\qquad
 G_c(s)=\tfrac12Ds^2+O(D|s|^3).
 \tag{34.10}
$$

记 $z_c=a_c\sqrt D$，为求上界，在指数 Markov 中取 $s=z_c/D=a_c/\sqrt D\to0$。由 (34.10)，
$\log\Pr(M\ge z_c)\le-s z_c+G_c(s)
 =-\frac12a_c^2+O(a_c^3/\sqrt D)$。
除以 $a_c^2$，条件 (34.7) 给上极限至多 $-1/2$。

为求匹配下界，固定 $\epsilon\in(0,1)$，改取倾斜参数 $s=(1+\epsilon)a_c/\sqrt D>0$。由 (34.9)–(34.10)，$\mathbb E_s M=(1+\epsilon+o(1))z_c$，$\operatorname{Var}_s(M)=O(D)$。在倾斜概率法下，区间事件 $B_c=\{z_c\le M\le(1+2\epsilon)z_c\}$ 的概率趋一：对充分大的 $c$，倾斜均值与两端相距至少 $\epsilon z_c/2$，Chebyshev 不等式及 $D/z_c^2=a_c^{-2}\to0$ 即得。变回原法，
$$
 \Pr(M\ge z_c)\ \ge\ \mathbb E_s[{\bf1}_{B_c}e^{-sM+G_c(s)}]
 \ \ge\ e^{-(1+2\epsilon)sz_c+G_c(s)}\mathbb P_s(B_c).
$$
取对数、除以 $a_c^2$，再用 (34.10)，得到下极限至少
$-(1+2\epsilon)(1+\epsilon)+(1+\epsilon)^2/2$。令 $\epsilon\downarrow0$ 得下极限不小于 $-1/2$，和上界匹配。对 $-M$，累积母函数为 $G_c(-s)$，仍有 (34.9) 及对称的小参数二次展开；相同倾斜论证给第二式。证毕。

这里的“Gaussian 型”严格指中偏差的对数指数率。比如 $a_c=(\log(2c))^{1/4}$ 满足 (34.7)，因 $D_c\sim\pi^{-2}\log(2c)$，对应的阈值与 $\log(2c)^{3/4}$ 同阶，而概率的对数主项是 $-\tfrac12(\log(2c))^{1/2}$。对于与 $D_c$ 同阶或更大的偏差，倾斜参数不再趋零，三阶以上累积结构可能产生影响；(34.8) 没有声称那一尺度也满足二次率。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 对单个成功概率 $1/2$ 的 Bernoulli 试验，写出中心化特征函数的模长，并核对 (34.1) 的单因子界。在 $s=\pi$ 时实际模长为多少？为什么总上界不必为零？

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 利用 (34.3) 求 $\sup_m\Pr(N_c=m)$ 的渐近，与 (33.1) 中的对数方差尺度结合，写成只含 $c$ 的首项。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 对 (34.6)，求 $H(x)$ 在 $x\downarrow0$ 时写到三次的 Taylor 展开。若 $z=D^{2/3}$，写出上界指数的首项阶，并判断它属于 (34.7) 的范围。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 从单因子的倾斜成功概率 $q(s)=\lambda e^s/(1-\lambda+\lambda e^s)$ 推导 (34.9)。解释为什么无论 $\lambda$ 多么接近零或一，相对方差比的上下界仍只依赖 $s$。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 令 $a_c=D_c^{1/4}$。使用 (34.8) 给 $\log\Pr(N_c-S_c\ge D_c^{3/4})$ 的精确领先阶；再将其换算成 $c\to\infty$ 时以 $\log(2c)$ 表示的首项。说明是否同时得到尾概率相对误差趋零。

</div>

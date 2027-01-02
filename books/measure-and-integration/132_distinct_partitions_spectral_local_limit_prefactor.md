# 第一百三十二章　互异正整数分拆数的局部极限定理与精确谱重数渐近

第130章在 $\gamma=1$ 时得到整数谱累积计数的对数渐近，第131章证明指数倾斜能量的高斯中心极限定理。为获得整数格点的概率渐近，本章估计特征函数在整个 Fourier 反演区间上的模长，并证明一致局部极限定理。最后结合热迹的常数项，确定互异正整数分拆数的精确相对渐近。

## 132.1 整数速率模型与梯形求积误差估计

本章专门取 $a_i=i$，设

$$
Z(t)=\prod_{j\ge1}(1+e^{-tj}),\qquad C=\int_0^\infty\log(1+e^{-x})dx=\pi^2/12.
$$

记 $p_j=(1+e^{tj})^{-1}$、$X_t=\sum_{j\ge1}j\xi_j$，其均值为 $m_t$、方差为 $V_t$、标准差 $\sigma_t=\sqrt{V_t}$。为确定精确的渐近前因子，除了 $\log Z(t)\sim C/t$ 这一主项外，还需确定常数项。

先证明下列梯形求积估计。若 $f$ 在 $[0,\infty)$ 上二次连续可微，$f,f''$ 绝对可积，$f(x)\to0$，且采样级数绝对收敛，则对 $t>0$，

$$
t\sum_{j=1}^\infty f(tj)
=\int_0^\infty f(x)dx-\frac t2 f(0)+O\left(t^2\int_0^\infty|f''(x)|dx\right).
$$

证明：对区间 $[a,a+t]$，设 $K(x)=(x-a)(a+t-x)/2$。两次分部积分给

$$
\frac t2[f(a)+f(a+t)]-\int_a^{a+t}f(x)dx
=\int_a^{a+t}K(x)f''(x)dx.
$$

因为 $K$ 在端点为零，第一次分部积分的边界项为零，留下 $-\int K'f'$。第二次分部积分给 $-[K'f]_a^{a+t}+\int K''f$，用 $K'(a)=t/2$、$K'(a+t)=-t/2$、$K''=-1$ 即得上式。$0\le K\le t^2/8$，故先对有限个相邻区间求和，用 $f$ 的绝对可积性控制总误差；令区间数趋无穷后用 $f$ 趋零及采样级数绝对收敛，得到所需公式，误差界中的常数可取 $1/8$。这一步无须使用 Euler–Maclaurin 求和公式的高阶展开。

对 $f(x)=\log(1+e^{-x})$，$f$ 光滑且指数衰减，$f''=e^x/(1+e^x)^2$ 可积，$f(0)=\log2$。因此

$$
\boxed{\log Z(t)=\frac Ct-\frac12\log2+O(t).}
$$

对 $f_1(x)=x/(1+e^x)$，有 $f_1(0)=0$、积分为 $C$，$f_1''$ 同样可积；因此

$$
m_t=t^{-1}\sum_{j\ge1}f_1(tj)=C t^{-2}+O(1).
$$

对 $f_2(x)=x^2e^x/(1+e^x)^2$，同样 $f_2(0)=0$，由第131章方差积分的计算，其积分为 $2C$。于是

$$
V_t=t^{-2}\sum_{j\ge1}f_2(tj)=2C t^{-3}+O(t^{-1}),\qquad
\sigma_t\sim\sqrt{2C}\,t^{-3/2}.
$$

上述误差由梯形求积公式逐一估计，并非对热迹的 $O(t)$ 项直接求导得到。

## 132.2 整数特征函数在基本周期内的模长估计

设 $\phi_t(\theta)=\mathbb E_t e^{i\theta X_t}$。由独立性及能量级数的收敛，得到

$$
\phi_t(\theta)=\prod_{j\ge1}(1-p_j+p_je^{ij\theta}).
$$

每个因子的模平方为 $1-4p_j(1-p_j)\sin^2(j\theta/2)$。利用 $1-v\le e^{-v}$ 对 $0\le v\le1$ 成立，取平方根后求乘积，

$$
|\phi_t(\theta)|\le
\exp\left(-2\sum_{j\ge1}p_j(1-p_j)\sin^2(j\theta/2)\right).
$$

令 $L=\lfloor1/t\rfloor$，以下取充分小的 $t$，故 $L$ 大且 $L\sim1/t$。对于 $1\le j\le L$，$tj\le1$，因 $p_j(1-p_j)=e^{tj}/(1+e^{tj})^2$ 在 $[0,1]$ 有正最小值，故

$$
|\phi_t(\theta)|\le
\exp\left(-c_0\sum_{j=1}^L\sin^2(j\theta/2)\right)
$$

对某固定 $c_0>0$ 成立。下面证明有限三角和的统一下界：

$$
\sum_{j=1}^L\sin^2(j\theta/2)\ge
c_1\min\{L,L^3\theta^2\},\qquad |\theta|\le\pi
$$

对充分大的 $L$、绝对 $c_1>0$ 成立。分三段讨论。

- 若 $|\theta|\le1/L$，则 $|j\theta|/2\le1/2$，由 $\sin u\ge2u/\pi$ 在 $[0,\pi/2]$ 成立，和至少为 $\theta^2\sum_{j\le L}j^2/\pi^2\ge cL^3\theta^2$。
- 若 $1/L<|\theta|\le 8\pi/L$，并取 $L\ge16\pi$，置 $q=\lfloor1/|\theta|\rfloor\ge2$。则 $q\le L$、$q\ge1/(2|\theta|)$，仅取前 $q$ 项，应用第一种情形的小角估计，得和至少 $c\theta^2 q^3\ge c'/|\theta|\ge c'L/(8\pi)$。
- 若 $8\pi/L<|\theta|\le\pi$，用 $\sin^2(j\theta/2)=(1-\cos j\theta)/2$ 以及有限等比和

$$
\left|\sum_{j=1}^Le^{ij\theta}\right|
\le\frac1{|\sin(\theta/2)|}\le\frac\pi{|\theta|}<L/8 .
$$

于是和至少为 $L/2-L/16$。

合并三段即可取得统一常数。特别

$$
\boxed{|\phi_t(\theta)|\le
e^{-c\min(L,L^3\theta^2)},\qquad |\theta|\le\pi.}
$$

该估计在整个基本频段成立，尤其给出了零频率邻域之外的一致指数衰减界。

![有限三角和的基本频段与零频邻域](assets/figures/ch132-trigonometric-sum.svg)

图132.1　取 L=128，左图给出有限三角和除以 L 在非负基本频段的数值曲线，右图以 z=Lθ 放大零频附近并标出 z=1。统一解析下界由正文分三段证明，图仅说明其结构。

## 132.3 标准化特征函数的积分收敛

令

$$
\psi_t(u)=e^{-iu m_t/\sigma_t}\phi_t(u/\sigma_t)
=\mathbb E_t e^{iu(X_t-m_t)/\sigma_t}.
$$

由第131章中心极限的实际特征函数证明，对每个固定实 $u$ 有 $\psi_t(u)\to e^{-u^2/2}$。由第2节模长界，在 $|u|\le\sigma_t/L$ 内（即 $|\theta|\le1/L$）有

$$
|\psi_t(u)|\le\exp(-cL^3 u^2/\sigma_t^2)
\le e^{-c' u^2},
$$

因为 $L^3/\sigma_t^2$ 趋于正数 $1/(2C)$。而 $\sigma_t/L\sim\sqrt{2C}t^{-1/2}\to\infty$。在 $\sigma_t/L<|u|\le\pi\sigma_t$ 的其余 Fourier 反演区间内，有 $|\psi_t(u)|\le e^{-cL}$。该部分的模长积分不超过 $2\pi\sigma_t e^{-cL}\to0$。

将 $\psi_t$ 在区间 $[-\pi\sigma_t,\pi\sigma_t]$ 外零延拓（零延拓仅用于积分比较，延拓后不再作为特征函数），由上述两段估计和支配收敛，

$$
\int_{\mathbb R}
\left|\mathbf1_{\{|u|\le\pi\sigma_t\}}\psi_t(u)-e^{-u^2/2}\right|du
\longrightarrow0.
$$

具体地，中心区间随 $t$ 变小最终包含任意固定的 $u$，其差由可积高斯包络支配，外围积分趋于零。因此得到 Fourier 反演所需的 $L^1$ 控制，而仅有中心极限定理提供的逐点特征函数收敛并不足以推出该结论。

## 132.4 一致格点局部极限定理

因为 $X_t$ 为非负整数值随机变量，因其概率质量之和为一，傅里叶级数绝对收敛，逐项积分得格上的 Fourier 系数反演公式

$$
\mathbb P_t(X_t=n)=\frac1{2\pi}\int_{-\pi}^\pi
e^{-in\theta}\phi_t(\theta)d\theta,\qquad n\in\mathbb Z.
$$

这可直接从概率质量级数（绝对和一）逐项积分得到：非零整数频率的指数在该区间积分为零。换元 $u=\sigma_t\theta$，

$$
\sigma_t\mathbb P_t(X_t=n)
=\frac1{2\pi}\int_{-\pi\sigma_t}^{\pi\sigma_t}
e^{-iu(n-m_t)/\sigma_t}\psi_t(u)\,du .
$$

另一方面标准高斯 Fourier 积分给

$$
\frac1{\sqrt{2\pi}}e^{-(n-m_t)^2/(2V_t)}
=\frac1{2\pi}\int_{\mathbb R}
e^{-iu(n-m_t)/\sigma_t}e^{-u^2/2}du .
$$

两式差的绝对值不超过第3节的 $L^1$ 差除以 $2\pi$，而与 $n$ 无关，因此

$$
\boxed{\sup_{n\in\mathbb Z}
\left|\sigma_t\mathbb P_t(X_t=n)
-\frac1{\sqrt{2\pi}}e^{-(n-m_t)^2/(2V_t)}\right|
\longrightarrow0.}
$$

这是一致绝对误差的局部极限定理。若某序列整数 $n(t)$ 满足 $(n(t)-m_t)/\sigma_t\to z$ 有限，则右边高斯密度趋于严格正值，从而 $\mathbb P_t(X_t=n(t))\sim e^{-z^2/2}/(\sqrt{2\pi}\sigma_t)$。若 $n(t)$ 与均值之差的标准化绝对值趋于无穷，此一致绝对误差结果一般不能推出相对误差趋于零。

## 132.5 互异正整数分拆数的精确渐近

记 $q(n)$ 为将非负整数 $n$ 表示为互异正整数之和的方式数（顺序不计，$q(0)=1$），即这一加权 Bernoulli 模型的整数特征值重数。倾斜概率给精确关系

$$
\mathbb P_t(X_t=n)=\frac{q(n)e^{-tn}}{Z(t)},\qquad
q(n)=Z(t)e^{tn}\mathbb P_t(X_t=n).
$$

给定大正整数 $n$，选择 $t_n=\sqrt{C/n}$。由第1节，$m_{t_n}=C/t_n^2+O(1)=n+O(1)$，故标准化偏差 $(n-m_{t_n})/\sigma_{t_n}\to0$。应用第4节，

$$
\mathbb P_{t_n}(X_{t_n}=n)\sim
\frac1{\sqrt{2\pi}\sigma_{t_n}}
\sim\frac{t_n^{3/2}}{2\sqrt{\pi C}}.
$$

由第132.1节热迹的常数项给

$$
Z(t_n)e^{nt_n}
=2^{-1/2}\exp(C/t_n+nt_n)(1+O(t_n))
\sim2^{-1/2}e^{2\sqrt{Cn}}.
$$

两式相乘得到

$$
q(n)\sim\frac{C^{1/4}}{2\sqrt{2\pi}}n^{-3/4}e^{2\sqrt{Cn}}
=\boxed{\frac{1}{4\,3^{1/4}n^{3/4}}
\exp\left(\pi\sqrt{\frac n3}\right)}.
$$

此处符号 $\sim$ 指两个正数列的比值趋于一。与第130章只有对数谱计数的主项不同，该结论给出整数特征值重数在其趋于无穷时的相对渐近，包括多项式前因子与精确常数。证明基于有限三角和界、局部极限及热迹常数项，不预先使用整数分拆数的渐近公式。

## 132.6 习题

<div data-mb-exercise="ch132-ex01">

证明二阶梯形求积公式及其误差上界，并分别应用于热迹、均值、方差，求第1节的展开。

</div>

<div data-mb-exercise="ch132-ex02">

用 Bernoulli 特征函数乘积推导模长界，并分三段证明三角和的统一下界。

</div>

<div data-mb-exercise="ch132-ex03">

从中心特征函数收敛及全域模长界证明归一化特征函数在反演区间扩张后的 $L^1$ 收敛。

</div>

<div data-mb-exercise="ch132-ex04">

利用整数 Fourier 反演得到均匀局部极限定理，并给出标准化偏差有有限极限时的单点相对渐近。

</div>

<div data-mb-exercise="ch132-ex05">

定义互异正整数分拆数，并用指定的倾斜时间、局部极限和常数热迹项推出精确谱重数渐近，验证最后常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十二章)

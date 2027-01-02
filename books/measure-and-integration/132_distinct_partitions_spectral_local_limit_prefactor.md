# 第一百三十二章　互异正整数分拆数的局部极限定理与精确谱重数渐近

第130章在 $\gamma=1$ 时得到整数谱累积计数的对数渐近，第131章又证明指数倾斜能量的 Gaussian 中心极限。但是要算出某个整数能量的单点概率，仍需控制特征函数在非中心频段的振荡。本章在整数速率模型中证明一致的局部极限定理，再结合热迹的常数项，得到不同部件整数分拆数的精确相对渐近。

## 132.1 整数模型与二阶梯形公式

本章专门取 $a_i=i$，设

$$
Z(t)=\prod_{j\ge1}(1+e^{-tj}),\qquad C=\int_0^\infty\log(1+e^{-x})dx=\pi^2/12.
$$

记 $p_j=(1+e^{tj})^{-1}$、$X_t=\sum_{j\ge1}j\xi_j$，其均值为 $m_t$、方差为 $V_t$、标准差 $\sigma_t=\sqrt{V_t}$。为了得到精确前因子，需要比 $\log Z(t)\sim C/t$ 多保留一个常数项。

先给出一个适用的梯形估计。若 $f$ 在 $[0,\infty)$ 上二次连续可微，$f,f''$ 绝对可积，$f(x)\to0$，且采样级数绝对收敛，则对 $t>0$，

$$
t\sum_{j=1}^\infty f(tj)
=\int_0^\infty f(x)dx-\frac t2 f(0)+O\left(t^2\int_0^\infty|f''(x)|dx\right).
$$

证明：对区间 $[a,a+t]$，设 $K(x)=(x-a)(a+t-x)/2$。两次分部积分给

$$
\frac t2[f(a)+f(a+t)]-\int_a^{a+t}f(x)dx
=\int_a^{a+t}K(x)f''(x)dx.
$$

因为 $K$ 在端点为零且 $K''=-1$，第一轮分部积分留下端点斜率项，第二轮即得上式。$0\le K\le t^2/8$，故逐区间求和，令区间数趋无穷后用 $f$ 趋零，得到所需公式，常数甚至可取 $1/8$。这一步无需使用一般 Euler–Maclaurin 全阶展开。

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

这些误差由梯形求和实际产生，不是对热迹的 $O(t)$ 项直接微分得来。

## 132.2 整数特征函数的全域模长界

设 $\phi_t(\theta)=\mathbb E_t e^{i\theta X_t}$。由独立性及有限子集能量的极限，得到

$$
\phi_t(\theta)=\prod_{j\ge1}(1-p_j+p_je^{ij\theta}).
$$

每个因子的模平方为 $1-4p_j(1-p_j)\sin^2(j\theta/2)$。利用 $1-v\le e^{-v}$ 对 $0\le v\le1$ 成立，取平方根后求乘积，

$$
|\phi_t(\theta)|\le
\exp\left(-2\sum_{j\ge1}p_j(1-p_j)\sin^2(j\theta/2)\right).
$$

令 $L=\lfloor1/t\rfloor$，只考虑充分小 $t$，所以 $L$ 大且 $L\sim1/t$。对于 $1\le j\le L$，$tj\le1$，因 $p_j(1-p_j)=e^{tj}/(1+e^{tj})^2$ 在 $[0,1]$ 有正最小值，故

$$
|\phi_t(\theta)|\le
\exp\left(-c_0\sum_{j=1}^L\sin^2(j\theta/2)\right)
$$

对某固定 $c_0>0$ 成立。现证明一个统一的有限三角和下界：

$$
\sum_{j=1}^L\sin^2(j\theta/2)\ge
c_1\min\{L,L^3\theta^2\},\qquad |\theta|\le\pi
$$

对充分大的 $L$、绝对 $c_1>0$ 成立。分三段讨论。

- 若 $|\theta|\le1/L$，则 $|j\theta|/2\le1/2$，由 $\sin u\ge2u/\pi$ 在 $[0,\pi/2]$ 成立，和至少为 $\theta^2\sum_{j\le L}j^2/\pi^2\ge cL^3\theta^2$。
- 若 $1/L<|\theta|\le 8\pi/L$，并取 $L\ge16\pi$，置 $q=\lfloor1/|\theta|\rfloor\ge2$。则 $q\le L$、$q\ge1/(2|\theta|)$，只取前 $q$ 项，仍用上述小角界，得和至少 $c\theta^2 q^3\ge c'/|\theta|\ge c'L/(8\pi)$。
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

这条估计排除了远离零的格频率处存在大的重复峰。它比单纯在零附近展开特征函数更强，是局部极限定理的核心。

## 132.3 归一化特征函数的积分收敛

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

因为 $L^3/\sigma_t^2$ 趋于正数 $1/(2C)$。而 $\sigma_t/L\sim\sqrt{2C}t^{-1/2}\to\infty$。在 $\sigma_t/L<|u|\le\pi\sigma_t$ 的其余 Fourier 反演区间内，有 $|\psi_t(u)|\le e^{-cL}$。这部分积分至多 $2\pi\sigma_t e^{-cL}\to0$。

将 $\psi_t$ 在区间 $[-\pi\sigma_t,\pi\sigma_t]$ 外延拓为零（这里只用于积分比较，不再称其为全实轴特征函数），由上述两段估计和支配收敛，

$$
\int_{\mathbb R}
\left|\mathbf1_{\{|u|\le\pi\sigma_t\}}\psi_t(u)-e^{-u^2/2}\right|du
\longrightarrow0.
$$

具体地，中心段指示随 $t$ 变小最终包含每个固定 $u$，其差由可积 Gaussian 包络支配，外围段积分趋零。这一步提供了反演所需要的 $L^1$ 控制，而一般中心极限定理仅给逐点收敛，不能用它直接替代。

## 132.4 一致的整数局部极限定理

因为 $X_t$ 始终为非负整数，格上的 Fourier 系数反演给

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

另一方面标准 Gaussian Fourier 积分给

$$
\frac1{\sqrt{2\pi}}e^{-(n-m_t)^2/(2V_t)}
=\frac1{2\pi}\int_{\mathbb R}
e^{-iu(n-m_t)/\sigma_t}e^{-u^2/2}du .
$$

两式差的绝对值不超过第3节的 $L^1$ 差除以 $2\pi$，且与 $n$ 无关，所以

$$
\boxed{\sup_{n\in\mathbb Z}
\left|\sigma_t\mathbb P_t(X_t=n)
-\frac1{\sqrt{2\pi}}e^{-(n-m_t)^2/(2V_t)}\right|
\longrightarrow0.}
$$

这是均匀绝对误差的局部极限定理。若某序列整数 $n(t)$ 满足 $(n(t)-m_t)/\sigma_t\to z$ 有限，则右边 Gaussian 密度有正极限，从而 $\mathbb P_t(X_t=n(t))\sim e^{-z^2/2}/(\sqrt{2\pi}\sigma_t)$。但若 $n(t)$ 远离中心许多标准差，此公式不保证相对误差趋零。

## 132.5 谱重数即不同部件整数分拆数

记 $q(n)$ 为将非负整数 $n$ 写成互不相同的正整数和的方式数（顺序不计，$q(0)=1$），也正是这一加权 Bernoulli 模型的整数本征值重数。倾斜概率给精确关系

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

同时第1节热迹的常数项给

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

这里的符号 $\sim$ 指两个正数列的比值趋于一。与第130章只有对数谱计数的主项不同，这个结果说明每个大整数能量的真实重数，包括其多项式前因子及精确常数。证明来自有限三角和界、局部极限及热迹常数项，没有依赖整数分拆渐近公式作为输入。

## 习题

<div data-mb-exercise="ch132-ex01">

证明二阶梯形公式及其误差上界，并分别应用于热迹、均值、方差，求第1节的展开。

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

定义不同部件的整数分拆数，并用指定的倾斜时间、局部极限和常数热迹项推出精确谱重数渐近，核对最后常数。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十二章)

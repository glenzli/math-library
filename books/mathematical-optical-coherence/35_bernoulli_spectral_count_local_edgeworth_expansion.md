# 第三十五章　谱计数的 Gaussian 局部近似怎样加入第一个偏斜修正

第三十四章给出了 sinc 积分谱 Bernoulli 计数的统一局部中心极限。它能告诉我们在一个标准差尺度内每个整数的概率大致为多少，却没有把计数分布的偏斜写入近似。本章使用原来独立 Bernoulli 乘积的同一 Fourier 反演公式，把三阶累积量保留到首个修正里，并给出对所有整数统一的定量余项。这是单格概率的局部 Edgeworth 展开，不是直接将连续 Gaussian 分布的密度当作离散概率。

## 35.1　计数与三阶累积量

沿用 (33.2) 的数学谱计数，暂记
$$
 N=\sum_j X_j,\qquad X_j\sim\operatorname{Bernoulli}(\lambda_j)
 \quad\text{相互独立},\qquad \sum_j\lambda_j<\infty .
$$
本章结果也适用于任何这样的有限或可数 Bernoulli 族。在 sinc 模型中 $\lambda_j=\lambda_j(c)$，前面已证明总方差 $D_c\to\infty$。写
$$
 S=\sum_j\lambda_j,\qquad D=\sum_j\lambda_j(1-\lambda_j),\qquad
 \kappa_3=\sum_j\lambda_j(1-\lambda_j)(1-2\lambda_j),
 \qquad M=N-S .
 \tag{35.1}
$$
总和 $N$ 几乎必然有限，$S,D$ 有限，$\kappa_3$ 绝对收敛且 $|\kappa_3|\le D$。以下研究总方差 $D$ 很大的情形；对于一列这样的族，所有误差常数将与每个具体参数 $\lambda_j$ 无关。$\kappa_3=\mathbb E M^3$ 可由下面的母函数求导或独立中心变量求和得到。

对单个参数 $\lambda\in[0,1]$，令在复数原点附近
$$
 f_\lambda(z)=\log(1-\lambda+\lambda e^z)-\lambda z .
 \tag{35.2}
$$
在 $|z|$ 足够小的复邻域选择在零点取零的解析对数。令 $q_\lambda(z)=\lambda e^z/(1-\lambda+\lambda e^z)$，则 $f_\lambda'=q_\lambda-\lambda$、$q_\lambda'=q_\lambda(1-q_\lambda)$。进一步得到
$$
 \begin{split}
 f_\lambda''&=q_\lambda(1-q_\lambda),\\
 f_\lambda'''&=q_\lambda(1-q_\lambda)(1-2q_\lambda),\\
 f_\lambda^{(4)}&=q_\lambda(1-q_\lambda)(1-6q_\lambda+6q_\lambda^2).
 \end{split}
 \tag{35.3}
$$
特别地，二、三阶导数在零处给出 (35.1) 中的单项。

**引理35.1（统一的单因子四阶余项）。** 存在绝对常数 $\eta>0,C<\infty$，使对于所有 $\lambda\in[0,1]$ 和复数 $|z|\le\eta$，
$$
 \left|f_\lambda(z)-\frac{\lambda(1-\lambda)}2z^2
       -\frac{\lambda(1-\lambda)(1-2\lambda)}6 z^3\right|
 \le C\lambda(1-\lambda)|z|^4 .
 \tag{35.4}
$$

**证明。** 取 $\eta$ 使 $|e^z-1|\le1/2$，从而
$|1-\lambda+\lambda e^z|\ge1/2$。这里对数可由 $\log(1+w)$ 在 $|w|<1$ 上的解析级数定义，且 $|q_\lambda|$ 一致有界。另外恒有
$$
 q_\lambda(z)(1-q_\lambda(z))
   =\frac{\lambda(1-\lambda)e^z}{(1-\lambda+\lambda e^z)^2}.
$$
故 (35.3) 的四阶导数模不超过绝对常数乘 $\lambda(1-\lambda)$，沿从零到 $z$ 的直线积分 Taylor 余项，且 $f_\lambda(0)=f_\lambda'(0)=0$，得到 (35.4)。当 $\lambda=0,1$ 时 $f_\lambda$ 恒为零，估计仍成立。证毕。

与仅对每个 Bernoulli 因子作三阶 Taylor 展开相比，这里的余项带有实际方差因子，累加后是 $CD|z|^4$ 而不是依赖试验次数的界；这对无限多接近确定的谱模态十分重要。

## 35.2　累积量级数与小频率近似

将引理35.1 对所有 $j$ 相加，在固定小圆盘上使用绝对一致收敛（被积项由常数乘 $\lambda_j(1-\lambda_j)|z|^2$ 控制），得到
$$
 \sum_j f_{\lambda_j}(z)=\tfrac12Dz^2+\tfrac16\kappa_3z^3+R(z),
 \qquad |R(z)|\le CD|z|^4 .
 \tag{35.5}
$$
在纯虚轴上，中心化特征函数 $\varphi_M(s)=\mathbb E e^{isM}$ 等于此和在 $z=is$ 的指数。理由是有限中心化计数的特征函数为对应有限乘积，而部分计数几乎必然收敛到 $N$、均值趋 $S$，由有界收敛得到极限。在实轴小邻域，类似恒等式可由第三十三章所有实指数矩有限与支配收敛得到，因此二、三阶和也确实是累积母函数的导数。

令 $\sigma=\sqrt D$，对 $s=t/\sigma$ 写
$$
 \varphi_M(t/\sigma)
 =e^{-t^2/2}\exp\left[\frac{\kappa_3}{6D^{3/2}}(it)^3
                                      +O(t^4/D)\right].
 \tag{35.6}
$$
记 $a=\kappa_3/(6D^{3/2})$，则 $|a|\le1/(6\sqrt D)$。取低频截断 $T=D^{1/8}$。当 $D$ 足够大且 $|t|\le T$，有 $|t|/\sigma\le\eta$，指数中的三次项模为 $O(D^{-1/2}T^3)=O(D^{-1/8})$，余项模为 $O(T^4/D)=O(D^{-1/2})$。利用复指数的余项界，在此区间一致有
$$
 \left|\varphi_M(t/\sigma)-e^{-t^2/2}[1+a(it)^3]\right|
 \le \frac{C_1}{D}e^{-t^2/2}(t^4+t^6).
 \tag{35.7}
$$
例如，将指数写作 $A+R$，其中 $A=a(it)^3$、$|R|\le Ct^4/D$；在 $|A|,|R|\le1$ 时，$|e^{A+R}-1-A|\le C_2(|R|+|A|^2)$，给出所述界。

## 35.3　统一的局部 Edgeworth 公式

记标准 Gaussian 密度 $\phi(x)=(2\pi)^{-1/2}e^{-x^2/2}$，三阶概率论 Hermite 多项式 $H_3(x)=x^3-3x$。

**定理35.2（首个偏度修正及统一误差界）。** 对 $D$ 足够大，存在与所有 Bernoulli 参数无关的常数 $C_3$ 使
$$
 \sup_{m\in\mathbb Z}
 \left|
   \sigma\Pr(N=m)-\phi(x_m)\left[1+
       \frac{\kappa_3}{6D^{3/2}}H_3(x_m)\right]
 \right|
 \le \frac{C_3}{D},\qquad
 x_m=\frac{m-S}{\sigma}.
 \tag{35.8}
$$

**证明。** 从 (34.4) 的 Fourier 反演出发，
$$
 \sigma\Pr(N=m)=\frac1{2\pi}\int_{-\pi\sigma}^{\pi\sigma}
                         e^{-itx_m}\varphi_M(t/\sigma)dt.
$$
低频 $|t|\le T$ 上，用 (35.7)，积分绝对误差至多
$C_1 D^{-1}\int_{\mathbb R}e^{-t^2/2}(t^4+t^6)dt=O(D^{-1})$。高频 $T<|t|\le\pi\sigma$ 上，由 (34.2) 控制 $|\varphi_M(t/\sigma)|\le e^{-2t^2/\pi^2}$，故积分尾为 $O(D^{-1})$（事实上比任意负幂衰减更快）。将代理积分 $e^{-t^2/2}[1+a(it)^3]$ 从 $[-T,T]$ 延伸至全实轴，尾部也是 $O(D^{-1})$，因为 $|a|=O(D^{-1/2})$ 且 Gaussian 吸收三次多项式。于是统一误差为 $O(D^{-1})$；相位模为一，所有估计与 $x_m$ 无关。

全实轴代理积分的常数项经 Fourier 反演为 $\phi(x_m)$。由积分内求导（Gaussian 乘多项式可积），$(it)^3$ 项对应 $-\phi'''(x_m)=H_3(x_m)\phi(x_m)$。由此得到 (35.8)。证毕。

因为 $\sup_x |H_3(x)\phi(x)|<\infty$，只保留 Gaussian 首项时，统一局部误差为 $O(D^{-1/2})$（在 $\sigma\Pr$ 的归一化中）。加入三阶修正后，这项统一绝对误差降为 $O(D^{-1})$。对于任意固定 $A$，在 $|x_m|\le A$ 的范围，$\phi(x_m)$ 有正下界，可以将 (35.8) 写为相对形式
$$
 \Pr(N=m)=\frac{\phi(x_m)}{\sigma}
     \left[1+\frac{\kappa_3}{6D^{3/2}}H_3(x_m)+O_A(D^{-1})\right].
 \tag{35.9}
$$
但在 $x_m$ 随 $D$ 走向很远的尾部时，$\phi(x_m)$ 可能远小于统一绝对误差，且多项式修正括号甚至可能为负。所以不能把 (35.8) 当作全尾部的相对近似。

## 35.4　在 sinc 谱尺度上的解释

对于第三十三章的 sinc 计数，$S_c=2c/\pi$、$D_c=\pi^{-2}\log c+O(1)$。因此 (35.8) 中的三阶系数至多为 $O((\log c)^{-1/2})$，而缩放后的单点概率余项为 $O((\log c)^{-1})$。这里没有借助更高阶谱迹的渐近公式；若另外能求出 $\kappa_3(c)$ 的更细规模，就可以进一步精确化三阶项，但它不是上述误差定理的假设。

例如对 $n$ 个同参数 $p$ 的 Bernoulli 变量，$D=np(1-p),\kappa_3=D(1-2p)$，所以修正系数是 $(1-2p)/(6\sigma)$。当 $p=1/2$，$\kappa_3=0$，Gaussian 的统一局部误差直接达到 $O(D^{-1})$；而 $p<1/2$ 时偏度为正，首项修正在较右位置如 $x> \sqrt3$ 为正。这个解释只针对有界标准化位置，不能用它推断更远尾部的概率。下一章将通过指数倾斜将远处整数搬到新概率法的中心，再求相对精度的局部和尾概率公式。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 对单参数 $\lambda$ 的 Bernoulli 变量，计算 $\mathbb E(X-\lambda)^3$，核对 (35.1) 中的三阶累积量项，并证明 $|\kappa_3|\le D$。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 从 $q'_\lambda=q_\lambda(1-q_\lambda)$ 独立推导 (35.3) 的四阶导数公式。解释为什么引理35.1 的常数不会随 $\lambda$ 趋近零或一而失控。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 对 $n$ 个相同参数 $p=1/4$ 的 Bernoulli 变量，求 $S,D,\kappa_3$ 和 (35.8) 的三阶系数；求 $x_m=1$ 时该多项式修正括号。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 若 $p=1/2$ 且 $n$ 为偶数，直接用 Stirling 公式的首个修正求二项分布中心概率的展开至相对 $n^{-1}$ 阶，与 (35.8) 的误差阶比较。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 对 $\phi(x)$ 连续求三次导数，核对 $-\phi'''(x)=H_3(x)\phi(x)$。说明 Fourier 反演中为什么三次 $(it)^3$ 对应负的三阶导数而非正的三阶导数。

</div>

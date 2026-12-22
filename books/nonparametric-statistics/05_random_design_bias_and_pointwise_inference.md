# 第五章　观测位置随机时，局部曲线为什么会偏

第三、四章把观测位置固定，再计算附近的读数怎样左右估计。若数据来自随手抽到的观测位置，窗口内的点本身也是随机的，点多的一侧常占了更大的权重。于是即使目标点不在边界，局部平均仍可能顺着曲线的斜率偏向点多的一侧。我们先用总体上的加权拟合把偏差算清楚，再把抽样波动分开；最后看看，仅用预测误差选出的带宽，为什么未必能直接给出针对真均值的置信区间。

## 5.1 先定义一个不随样本改变的局部目标

取独立同分布样本 $(X_i,Y_i)$，$i=1,\ldots,n$。设 $X$ 的密度为 $f$，在内点 $x_0$ 的邻域内，回归均值 $m(x)=\mathbb E(Y\mid X=x)$ 与 $f(x)$ 都二次连续可微，且 $f_0=f(x_0)>0$。只对这个邻域作光滑性假设。取有界、非负、偶对称的核 $K$，在 $[-1,1]$ 外为零，满足 $\int K(u)\,du=1$，并记
$$
\mu_2=\int u^2K(u)\,du>0,\qquad R(K)=\int K(u)^2\,du.
$$
给定带宽 $h>0$，对每个观测定义标准化距离 $U_i=(X_i-x_0)/h$。用阶数 $\ell=0,1$ 区分局部常数与局部线性，写 $\phi_0(u)=1$、$\phi_1(u)=(1,u)^{\mathsf T}$。相应正规方程是
$$
\widehat A_{h,\ell}=\frac1{nh}\sum_iK(U_i)\phi_\ell(U_i)\phi_\ell(U_i)^{\mathsf T},
\qquad
\widehat b_{h,\ell}=\frac1{nh}\sum_iK(U_i)\phi_\ell(U_i)Y_i .
\tag{5.1}
$$
沿用第四章的最小二乘，当矩阵可逆时取 $\widehat\beta_{h,\ell}=\widehat A_{h,\ell}^{-1}\widehat b_{h,\ell}$，其首坐标 $\widehat m_{h,\ell}$ 是在 $x_0$ 的拟合值。用总体矩
$$
\begin{aligned}
A_{h,\ell}&=\int K(u)\phi_\ell(u)\phi_\ell(u)^{\mathsf T} f(x_0+hu)\,du,\\
b_{h,\ell}&=\int K(u)\phi_\ell(u)m(x_0+hu) f(x_0+hu)\,du
\end{aligned}
\tag{5.2}
$$
代替样本矩，定义 $\beta_{h,\ell}=A_{h,\ell}^{-1}b_{h,\ell}$ 及其首坐标 $m_{h,\ell}$。总体矩阵在 $h\downarrow0$ 时分别趋于 $f_0$、$f_0\operatorname{diag}(1,\mu_2)$，均正定，故足够小的 $h$ 上总体目标有定义。$m_{h,\ell}$ 不随样本改变，但不是一般意义下 $\mathbb E\widehat m_{h,\ell}$：样本矩阵求逆后再取期望，不能用总体矩阵的逆替换。

## 5.2 设计密度的一阶变化只进了局部平均

**命题 5.1（内点的两个偏差系数）。** 当 $h\downarrow0$，
$$
m_{h,0}-m(x_0)=h^2 B_0+o(h^2),\qquad
m_{h,1}-m(x_0)=h^2 B_1+o(h^2),
$$
其中
$$
B_0=\frac{\mu_2}{2}\left(m''(x_0)+2m'(x_0)\frac{f'(x_0)}{f_0}\right),
\qquad
B_1=\frac{\mu_2}{2}m''(x_0).
\tag{5.3}
$$

**证明。** 对局部常数，分子和分母分别按 $mf$ 和 $f$ 做 Taylor 展开；在 $|u|\le1$ 上二阶余项一致为 $o(h^2)$。因 $K$ 为偶函数，奇数一次项积分为零。先在分子中减掉 $m(x_0)$ 倍的分母，再除以趋于 $f_0$ 的分母，得到二次项
$$
\frac{h^2\mu_2}{2f_0}\left[(mf)''(x_0)-m(x_0)f''(x_0)\right]
=h^2 B_0 .
$$
对局部直线，取可精确拟合的一阶基准 $\beta^\circ=(m(x_0),hm'(x_0))^{\mathsf T}$。由（5.2），
$$
b_{h,1}-A_{h,1}\beta^\circ
= \frac{h^2 m''(x_0)}{2}\int K(u)\phi_1(u)u^2 f(x_0+hu)\,du+o(h^2).
$$
积分的极限向量为 $(f_0\mu_2,0)^{\mathsf T}$：第二坐标的主要部分是三次奇函数的积分。乘趋于 $f_0^{-1}\operatorname{diag}(1,\mu_2^{-1})$ 的矩阵 $A_{h,1}^{-1}$，得到 $\beta_{h,1}-\beta^\circ=h^2(B_1,0)^{\mathsf T}+o(h^2)$。其首坐标为所求。与第四章相同，一阶趋势先由局部直线精确再现，设计密度的斜率便没有机会与 $m'$ 相乘成为二阶项。

**例 5.2（真曲线没有弯，窗口平均也会偏）。** 在 $[-1,1]$ 上取密度 $f(x)=(1+\alpha x)/2$，$|\alpha|<1$，条件均值 $m(x)=b x$，目标点 $x_0=0$。用箱形核 $K(u)=\mathbf1_{\{|u|\le1\}}/2$ 和 $0<h\le1$，则
$$
m_{h,0}=\frac{\int K(u)\,bhu(1+\alpha hu)\,du}{\int K(u)(1+\alpha hu)\,du}
=\frac{b\alpha h^2}{3},\qquad m_{h,1}=0 .
$$
后一等式是因为直线 $bhu$ 本来就在拟合空间，正规方程精确再现它。前一等式来自点的密度而非曲线弯曲；即使 $m''(0)=0$，$\alpha b$ 不为零时仍有偏差。

## 5.3 误差的规模由窗口内样本量决定

**定理 5.3（随机设计下的点态正态极限）。** 在上述假设下，令 $\sigma^2(x)=\operatorname{Var}(Y\mid X=x)$ 在 $x_0$ 连续且 $\sigma_0^2=\sigma^2(x_0)>0$。再假设某邻域内 $\mathbb E(|Y-m(X)|^3\mid X=x)$ 一致有界（对 $f(x)\,dx$ 几乎处处）。设固定带宽序列 $h=h_n\to0$、$nh\to\infty$。对 $\ell=0,1$，
$$
\sqrt{nh}\bigl(\widehat m_{h,\ell}-m_{h,\ell}\bigr)
\ \Rightarrow\ \mathcal N(0,V),\qquad V=\frac{\sigma_0^2 R(K)}{f_0}.
\tag{5.4}
$$
样本矩阵不满秩时可暂取估计为零；该事件的概率趋零，不改变极限。结论针对固定的内点及预先给定的带宽序列。

**证明。** 固定 $\ell$，简写 $\phi=\phi_\ell$。$\widehat A_{h,\ell}$ 各分量的期望等于 $A_{h,\ell}$ 的相应分量。每个求和项有界，只在概率为 $O(h)$ 的窗口内非零，因此归一化后每个矩阵分量的方差为 $O(1/(nh))$。Chebyshev 不等式给 $\widehat A_{h,\ell}\to A_\ell$ 于概率，其中 $A_0=f_0$、$A_1=f_0\operatorname{diag}(1,\mu_2)$ 是正定的极限矩阵。逆矩阵的连续性给出高概率可逆且逆收敛。

令
$$
Z_{i,h}=K(U_i)\phi(U_i)\bigl[Y_i-\phi(U_i)^{\mathsf T}\beta_{h,\ell}\bigr].
$$
总体正规方程给 $\mathbb EZ_{i,h}=0$。由命题 5.1 的计算，在 $|u|\le1$ 上，$m(x_0+hu)-\phi(u)^{\mathsf T}\beta_{h,\ell}$ 一致趋零；$\ell=0$ 时其量级为 $O(h)$，$\ell=1$ 时为 $O(h^2)$。条件二阶矩分解以及换元 $x=x_0+hu$ 给
$$
\frac1h\mathbb E[Z_{i,h}Z_{i,h}^{\mathsf T}]
\longrightarrow f_0\sigma_0^2 \int K(u)^2\phi(u)\phi(u)^{\mathsf T}\,du
=:C_\ell .
$$
其中条件二阶矩是 $\sigma^2(x_0+hu)$ 加上上述确定残差的平方；在窗口内有界，故可用支配收敛。三阶矩假设同样给 $\mathbb E\|Z_{i,h}\|^3=O(h)$，因 $\phi,K$ 在窗口上有界。

对固定向量 $s$，展开 $e^{\mathrm i s^{\mathsf T}Z_{i,h}/\sqrt{nh}}$ 到二阶；一次项期望为零，余项有界于常数乘 $h/(nh)^{3/2}$。将期望的 $n$ 次幂作为和的特征函数时，余项乘 $n$ 为 $O((nh)^{-1/2})$，趋于零，二次项给极限 $e^{-s^{\mathsf T}C_\ell s/2}$。由特征函数连续性定理，$(nh)^{-1/2}\sum_iZ_{i,h}\Rightarrow\mathcal N(0,C_\ell)$。而样本正规方程给出
$$
\sqrt{nh}\,(\widehat\beta_{h,\ell}-\beta_{h,\ell})
=\widehat A_{h,\ell}^{-1}\frac1{\sqrt{nh}}\sum_iZ_{i,h}
$$
在可逆事件上精确成立。应用 Slutsky 定理，首行的极限乘子对两种拟合分别为 $1/f_0$ 与 $(1/f_0,0)$，且 $C_\ell$ 首个对角元相同，故首坐标的极限方差都是 $V$。

## 5.4 置信区间究竟围绕谁

若 $nh^5\to0$，则 $\sqrt{nh}\,h^2\to0$。由（5.3）及（5.4），可把中心换成 $m(x_0)$，极限仍为均值零的正态。若 $h=cn^{-1/5}$，$c>0$，则 $\sqrt{nh}\,h^2\to c^{5/2}$，针对 $m(x_0)$ 的极限均值是 $c^{5/2}B_\ell$。这说明在常用的误差平衡尺度上，系统偏差与随机波动同阶；擅自把极限中心写成零会漏掉一个常数。

例如另假设目标邻域的条件四阶矩 $\mathbb E(|Y|^4\mid X=x)$ 一致有界，可取
$$
\widehat f_0=\frac{1}{nh}\sum_i K(U_i),\quad
\widehat\sigma_0^2=\frac{\sum_iK(U_i)Y_i^2}{\sum_iK(U_i)}
           -\left(\frac{\sum_iK(U_i)Y_i}{\sum_iK(U_i)}\right)^2 .
$$
三个和除以 $nh$，期望分别趋于 $f_0$、$f_0[\sigma_0^2+m(x_0)^2]$（带平方的项）及 $f_0m(x_0)$；方差都是 $O(1/(nh))$，因为只有窗口内的 $O(h)$ 概率贡献，而且其所需条件二阶矩有界。故 $\widehat f_0\to f_0$、$\widehat\sigma_0^2\to\sigma_0^2$ 于概率；和为零时任意补定义不影响结论。在 $nh^5\to0$ 下，Slutsky 定理给出渐近点态区间
$$
\widehat m_{h,\ell}\ \pm\ z_{1-\alpha/2}
\sqrt{\frac{\widehat\sigma_0^2 R(K)}{nh\,\widehat f_0}},
\qquad 0<\alpha<1 ,
$$
其中 $z_{1-\alpha/2}$ 是标准正态分位数。它没有给出全曲线的同时覆盖，也没有就下一章数据选出的带宽自动成立。关于局部线性如何适应设计密度，可对读 [Fan 的原始论文《Design-adaptive Nonparametric Regression》](https://doi.org/10.1080/01621459.1992.10476255)。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　在 $[-1,1]$ 上取密度 $f(x)=(1+x/2)/2$，$m(x)=2+3x+4x^2$，误差条件方差在 $0$ 为 $2$，并满足定理 5.3 的其余条件。用箱形核及 $h=n^{-1/5}$ 在 $x_0=0$ 拟合。求两个以真均值定中心的根号 $nh$ 尺度极限律。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　沿用例 5.2 的密度与直线，改用三角核 $K(u)=(1-|u|)_+$。求其 $\mu_2,R(K)$，并算两个总体目标的精确值（$0<h\le1$）。若条件方差在 $0$ 为 $\sigma_0^2$，将该核的极限方差与箱形核比较。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　设 $X$ 在 $[-1,1]$ 上均匀，目标点为 $0$，用箱形核，带宽满足 $nh\to\lambda\in(0,\infty)$。求局部常数没有入窗点的概率极限，以及局部线性正规方程不能唯一求解的概率极限。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　设 $h=n^{-\gamma}$，$\gamma>0$。求使定理 5.3 适用且关于 $m(x_0)$ 的极限仍以零为中心的充分指数范围。若 $B_\ell\ne0$，比较 $\gamma=1/5$ 和 $0<\gamma<1/5$ 时以真均值定中心的统计量。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　对局部常数拟合，记 $w_i=K(U_i)/\sum_j K(U_j)$，$n_{\mathrm{eff}}=1/\sum_i w_i^2$。证明 $n_{\mathrm{eff}}/(nh)\to f_0/R(K)$ 于概率。如果误差条件同方差 $\sigma^2$，解释它如何与（5.4）的方差系数吻合。

</div>

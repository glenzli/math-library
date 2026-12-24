# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由命题 1.5，第一次读数前的预测均值是 $\bar m_1=-1$，预测方差是 $\bar P_1=P_0+q=3$，所以预测分布为 $\mathcal N(-1,3)$。读到 $y_1=1$ 后，有
$$
K_1=\frac{3}{3+2}=\frac35,\qquad
m_1=-1+\frac35\bigl(1-(-1)\bigr)=\frac15,\qquad
P_1=\left(1-\frac35\right)3=\frac65.
$$
滤波分布为 $\mathcal N(1/5,6/5)$。新读数的权重是 $3/5$，大于预测均值的权重 $2/5$。这里应当把读数方差 $2$ 与预测方差 $3$ 比较，而不是与过程噪声方差 $1$ 比较。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 命题 1.5 给出 $0<K_1,K_2<1$，并且这两个权重不随读数值改变。展开两步均值更新：
$$
m_2=(1-K_2)(1-K_1)m_0+(1-K_2)K_1y_1+K_2y_2.
$$
因此 $a=(1-K_2)(1-K_1)$，$b=(1-K_2)K_1$，$c=K_2$，特别地 $b>0$。又由第一步的方差公式，
$$
P_1=(1-K_1)\bar P_1
=\frac{r\bar P_1}{\bar P_1+r}=rK_1.
$$
第二步有 $\bar P_2=P_1+q$，所以
$$
\frac{K_2}{1-K_2}=\frac{\bar P_2}{r}
=K_1+\frac qr,\qquad
c-b=(1-K_2)\frac qr>0.
$$
原次序减去交换次序所得的均值之差为
$$
(by_1+cy_2)-(by_2+cy_1)
=(1-K_2)\frac qr(y_2-y_1).
$$
因此读数不等时，交换次序必改变均值。其他量固定时，差的绝对值不超过 $(q/r)|y_2-y_1|$，所以在 $q\downarrow 0$ 时趋于零。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 不能。由定义 1.1，
$$
X_2-m_0=(X_0-m_0)+W_1+W_2,\qquad E=V_1-W_2.
$$
$X_0-m_0,W_1,W_2,V_1$ 相互独立且各自均值为零。展开乘积取期望时，两个不同量相乘的各项期望都是零；唯一留下的是 $-W_2^2$ 那一项。因此
$$
\mathbb E[(X_2-m_0)E]=-\mathbb E[W_2^2]=-q\ne 0.
$$
若 $E$ 与 $X_2$ 独立，该期望必等于两个均值的乘积，即零。这条旧读数的误差中含有 $-W_2$，而第二时刻的真值中含有 $W_2$。即使误差的均值和方差都算对了，也不能把它当作命题 1.4 所要求的独立噪声。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 命题 1.5 给出 $\bar P_t=P+q$ 和 $P_t=r(P+q)/(P+q+r)$，于是
$$
P_t-P
=\frac{r(P+q)-P(P+q+r)}{P+q+r}
=\frac{rq-P^2-qP}{P+q+r}.
$$
分母为正。令分子为零，解 $P^2+qP-rq=0$。由于 $q,r>0$，$\sqrt{q^2+4rq}>q$，所以两个根中恰有一个为正：
$$
P_*=\frac{\sqrt{q^2+4rq}-q}{2}.
$$
又因为 $rq=P_*^2+qP_*$，分子可以写成 $(P_*-P)(P_*+P+q)$。第二个因子为正，所以 $0<P<P_*$ 时 $P_t>P$，$P=P_*$ 时持平，$P>P_*$ 时 $P_t<P$。反例 1.7 中持平的参数 $q=1,r=2$ 对应的阈值正是 $1$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 记 $D=P_s+q+r>0$。要回看 $X_s$，将下一条读数写成 $Y_{s+1}=X_s+(W_{s+1}+V_{s+1})$。依定义 1.1，括号中的和独立于 $(X_s,Y_{1:s})$，并由命题 1.3 服从 $\mathcal N(0,q+r)$。所以在给定前 $s$ 条读数后，仍可用命题 1.4 对 $X_s$ 更新。它在全部 $s+1$ 条读数下的条件分布是
$$
\mathcal N\left(
m_s+\frac{P_s}{D}(y_{s+1}-m_s),\
\frac{P_s(q+r)}{D}
\right).
$$
要估计的若是 $X_{s+1}$，则由命题 1.5，先把预测方差加到 $P_s+q$，再用误差方差为 $r$ 的读数更新。$X_{s+1}$ 在同一组读数下的条件分布是
$$
\mathcal N\left(
m_s+\frac{P_s+q}{D}(y_{s+1}-m_s),\
\frac{(P_s+q)r}{D}
\right).
$$
记第一个分布的方差为 $P_{s\mid s+1}$。因为 $D>q+r$，所以 $P_{s\mid s+1}<P_s$。比较两个时刻在相同读数下的方差，有
$$
P_{s+1}-P_{s\mid s+1}
=\frac{(P_s+q)r-P_s(q+r)}{D}
=\frac{q(r-P_s)}{D}.
$$
这里 $s\ge 1$，所以 $P_s$ 是至少用过一条读数后的方差。由命题 1.5，$P_s=r\bar P_s/(\bar P_s+r)<r$。上式因此为正，得到 $P_{s\mid s+1}<P_{s+1}$。这项比较用的是同一组读数，却比较了两个不同的温差随机变量。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 先验 $\bar P=vv^{\mathsf T}$，其中 $v=(1,2)^{\mathsf T}$。读数矩阵是 $H=(1,1)$，$Hv=3$，于是
$$
S=H\bar P H^{\mathsf T}+1=10,\qquad
K=\frac{\bar P H^{\mathsf T}}{10}=\frac3{10}v.
$$
给定 $Y=3$，均值为 $(9/10)v=(9/10,9/5)^{\mathsf T}$，协方差为
$$
P=\bar P-KSK^{\mathsf T}=\frac1{10}vv^{\mathsf T}
=\frac1{10}\begin{pmatrix}1&2\\2&4\end{pmatrix}.
$$
尤其 $X_2-2X_1$ 的条件均值和方差都为零，所以第二分量仍等于第一分量的两倍，条件分布仍只支持在原来那条直线上。也可把 $Y=3U+V$ 作为对 $U$ 的标量线性观测，先得到 $U\mid Y=3\sim\mathcal N(9/10,1/10)$，再把它乘以列向量 $v$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** $S=2+2=4$，所以
$$
K=\frac14\begin{pmatrix}2\\-1\end{pmatrix}
=\begin{pmatrix}1/2\\-1/4\end{pmatrix},\qquad
m=K\cdot2=\begin{pmatrix}1\\-1/2\end{pmatrix}.
$$
用式 (2.2)，减去的协方差为
$$
\bar P-P=\frac14
\begin{pmatrix}2\\-1\end{pmatrix}\begin{pmatrix}2&-1\end{pmatrix}
=\begin{pmatrix}1&-1/2\\-1/2&1/4\end{pmatrix},
$$
所以 $P=\begin{pmatrix}1&-1/2\\-1/2&7/4\end{pmatrix}$。第二分量与第一分量的先验协方差为 $-1$，也就是与读数的协方差，因此读数高于预期时第二分量的条件均值向负方向修正。第二分量的方差也由 $2$ 降为 $7/4$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** $X$ 为标准高斯。给定符号，$Y$ 是 $U$ 或 $-U$，两者都是标准高斯，故 $Y$ 也是，且 $Y$ 与符号 $\varepsilon$ 独立。因为均值为零，
$$
\operatorname{Cov}(X,Y)=\mathbb E[\varepsilon U^2]=\mathbb E[\varepsilon]\,\mathbb E[U^2]=0.
$$
但 $|X|=|Y|$ 恒成立。例如令 $p=\mathbb P(|U|\le1)\in(0,1)$，则 $|X|\le1$ 与 $|Y|\le1$ 的交概率为 $p$ 而非 $p^2$，不可能独立。又因 $X=\varepsilon Y$，给定 $Y$ 后符号仍均匀，所以 $\mathbb E[X\mid Y]=0$、$\operatorname{Var}(X\mid Y)=Y^2$。定理 2.1 需要联合高斯；若这里联合高斯，零协方差就会推出独立，已与上面的事实矛盾。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 把两观测叠成列，$H=(1,1)^{\mathsf T}$，$R=\operatorname{diag}(1,2)$。由式 (2.2)，
$$
S=\begin{pmatrix}2&1\\1&3\end{pmatrix},\quad
S^{-1}=\tfrac15\begin{pmatrix}3&-1\\-1&2\end{pmatrix},\quad
K=(2/5,1/5).
$$
记 $\delta_i=y_i-m$，批量更新的均值为 $m+2\delta_1/5+\delta_2/5$，方差为 $1-K(1,1)^{\mathsf T}=2/5$。

先读 $y_1$，第一步增益 $1/2$，方差变成 $1/2$；再用方差 $2$ 的读数，增益 $(1/2)/(1/2+2)=1/5$。均值成为 $m+\delta_1/2+(\delta_2-\delta_1/2)/5$，方差为 $(1-1/5)/2=2/5$。若先读 $y_2$，第一步增益 $1/3$，方差变成 $2/3$；再用方差 $1$ 的读数，增益 $2/5$。均值成为 $m+\delta_2/3+(2/5)(\delta_1-\delta_2/3)$，方差为 $(1-2/5)(2/3)=2/5$。两式展开都与批量更新一致。与第一章改变时间顺序的情形不同，这里的两条读数针对同一个 $U$，没有夹着一步状态漂移。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 由第一次更新 $m_1=(2/3)Y_1$，故 $\nu_1=Y_1$、$\nu_2=Y_2-(2/3)Y_1$。展开 $Y_1=X_0+W_1+V_1$、$Y_2=X_0+W_1+W_2+V_2$。所有基本量独立，相关只来自共有的 $X_0+W_1$，所以
$$
\operatorname{Var}(Y_1)=3,\quad \operatorname{Var}(Y_2)=4,\quad
\operatorname{Cov}(Y_1,Y_2)=2.
$$
于是
$$
\operatorname{Var}(\nu_1)=3,\quad
\operatorname{Var}(\nu_2)=4-\tfrac43\cdot2+\tfrac49\cdot3=\tfrac83,\quad
\operatorname{Cov}(\nu_1,\nu_2)=2-\tfrac23\cdot3=0.
$$
两项新息是同一组独立高斯量的线性组合，故联合高斯。零交叉协方差由此确实推出独立。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 第一章得到 $m_1=P_1=2/3$、$\bar m_2=2/3$、$\bar P_2=5/3$，末时刻 $m_2=3/2,P_2=5/8$。转移系数为 $1$，所以 $J_1=(2/3)/(5/3)=2/5$。代入式 (3.3)：
$$
m_{1\mid2}=\tfrac23+\tfrac25(\tfrac32-\tfrac23)=1,\qquad
P_{1\mid2}=\tfrac23+\tfrac4{25}(\tfrac58-\tfrac53)=\tfrac12.
$$
这与例题 1.9 的结果一致。式 (3.4) 还给出跨时刻条件协方差 $J_1P_{2\mid2}=(2/5)(5/8)=1/4$。加入了两次读数，也没有让两个时刻的状态误差变成独立。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 当 $F_{t+1}=0$ 时，$X_{t+1}=W_{t+1}$。此后的状态和读数只由这一步及后面的过程噪声和读数噪声生成，与 $(X_t,Y_{1:t})$ 独立。因此未来读数不改变 $X_t$ 给定 $Y_{1:t}$ 的分布。另一方面，在式 (3.1) 中 $P_t F_{t+1}^{\mathsf T}=0$，故 $J_t=0$，式 (3.3) 直接给出 $m_{t\mid T}=m_t,P_{t\mid T}=P_t$。

反过来，取标量模型 $P_t=1$、$F_{t+1}=1$、$Q_{t+1}=1$，令之后的所有 $H_s=0$ 且 $R_s=1$。则 $J_t=1/2\ne0$，但是各未来读数 $Y_s=V_s$ 都是独立噪声，没有状态信息，所以仍无改进。这说明 $J_t$ 能传回信息，不代表后面一定有信息可传。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 记 $A=\bar P_{t+1}$、$F=F_{t+1}$、$S=h^{\mathsf T}Ah+r>0$。由下一步滤波更新，$A-P_{t+1}=Ahh^{\mathsf T}A/S$。由于 $J_tA=P_tF^{\mathsf T}$，代入式 (3.3) 可得
$$
P_t-P_{t\mid t+1}
=J_t(A-P_{t+1})J_t^{\mathsf T}
=\frac{ww^{\mathsf T}}{S},\qquad w=P_t F^{\mathsf T}h.
$$
它是一个外积除以正数，秩在 $w\ne0$ 时为一，否则为零。对 $z^{\mathsf T}X_t$，方差恰好减少 $(z^{\mathsf T}w)^2/S$，所以严格减小当且仅当 $z^{\mathsf T}w\ne0$。即使 $h$ 只读一个分量，$w$ 仍可含许多非零坐标。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 对 $t\le T$，$X_T$ 是 $X_t$ 加上与它独立的后续漂移。于是
$$
\operatorname{Var}(X_t)=t+1,\quad
\operatorname{Cov}(X_t,Y)=t+1,\quad
\operatorname{Var}(Y)=T+2.
$$
定理 2.1 直接给出
$$
m_{t\mid T}=\frac{t+1}{T+2}y,\qquad
P_{t\mid T}=t+1-\frac{(t+1)^2}{T+2}.
$$
$t=T$ 的值正是末时刻一次滤波的结果。对任何 $t<T$，此前无有效读数，故 $m_t=\bar m_{t+1}=0$、$P_t=t+1$、$\bar P_{t+1}=t+2$，反向增益为 $J_t=(t+1)/(t+2)$。把下一时刻的直接式代入反向均值递推：
$$
m_t+J_t(m_{t+1\mid T}-\bar m_{t+1})
=\frac{t+1}{t+2}\frac{t+2}{T+2}y
=\frac{t+1}{T+2}y.
$$
方差方面，$P_{t+1\mid T}-\bar P_{t+1}=-(t+2)^2/(T+2)$，乘以 $J_t^2$ 后是 $-(t+1)^2/(T+2)$，恰好得到所需差额。因此直接条件投影与逐步回传一致，$t=0$ 也适用。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 固定 $\mathcal Y_t$。若 $u\in\ker A$，则 $u^{\mathsf T}(X_{t+1}-\bar m_{t+1})$ 的条件均值为零、条件方差为 $u^{\mathsf T}Au=0$，所以它条件几乎处处为零。对 $X_t$ 与这个量取交叉协方差便得到 $Cu=0$。

由谱分解，$A^+ A$ 是投到 $(\ker A)^\perp$ 的正交投影，而 $C$ 在 $\ker A$ 上为零，因此 $C A^+ A=C$。令 $J_t=C A^+$、$E_t=X_t-m_t-J_t(X_{t+1}-\bar m_{t+1})$，则
$$
\operatorname{Cov}(E_t,X_{t+1}\mid\mathcal Y_t)=C-J_tA=0.
$$
尽管预测分布退化，这两块仍条件联合高斯，所以条件独立。按引理 3.1 的同一噪声分块，$E_t$ 也条件独立于由 $X_{t+1}$ 和独立噪声形成的全部后续读数。展开协方差并用 $J_tA=C$，仍得 $\operatorname{Cov}(E_t\mid\mathcal Y_t)=P_t-J_t A J_t^{\mathsf T}$。故加入后续读数后，式 (3.2) 的条件均值与协方差仍按式 (3.3) 回传。$A^+$ 并不是给零方差方向添加不确定性；它只在条件预测可能变化的子空间上作反向投影。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 依次计算 $C=(1,0,0)$、$CA=(0,1,0)$、$CA^2=(0,0,1)$，于是
$$
\mathcal O_1=(1,0,0),\qquad
\mathcal O_2=\begin{pmatrix}1&0&0\\0&1&0\end{pmatrix},\qquad
\mathcal O_3=I_3.
$$
秩分别为 $1,2,3$，最短窗口为三次读数。这个窗口的堆叠误差协方差是 $\Xi=rI_3$，因此 $G_\Xi=(1/r)I_3$，估计直接等于三次读数排成的列向量，误差协方差为 $G_\Xi^{-1}=rI_3$。虽然每次读数只看一个状态分量，但不同的采样时刻读到的是不同的初始分量。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 两次读数的矩阵和行列式分别是
$$
\mathcal O_2=\begin{pmatrix}1&1\\1&1+\eta\end{pmatrix},\qquad \det\mathcal O_2=\eta.
$$
若 $\eta=0$，$A=I_2$，所有读数的无噪声部分都只给出两分量之和，这个方向的缺失不会由延长窗口解决。若 $\eta\ne0$，两次读数已经满秩。作差得到 $Y_1-Y_0=\eta x_{0,2}+\varepsilon_1-\varepsilon_0$，故
$$
\widehat x_{0,2}=\frac{Y_1-Y_0}{\eta},\qquad
\operatorname{Var}(\widehat x_{0,2})=\frac{r_0+r_1}{\eta^2}.
$$
这一估计无偏，但当两行很接近时，输出差中来自第二分量的信号被 $\eta$ 缩小，而两次误差的差没有同比缩小，所以除回去会放大噪声。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 两步状态分别为 $X_1=2x_0+W_1$ 与 $X_2=4x_0+2W_1+W_2$。因此
$$
(Y_0,Y_1,Y_2)^{\mathsf T}
=(1,2,4)^{\mathsf T}x_0+
(V_0,\ W_1+V_1,\ 2W_1+W_2+V_2)^{\mathsf T}.
$$
按照噪声的独立性，第一项误差与后两项都不相关；后两项共享 $W_1$，系数为 $1$ 和 $2$。所以该误差列的协方差是
$$
\begin{pmatrix}
r&0&0\\
0&q+r&2q\\
0&2q&5q+r
\end{pmatrix}.
$$
即使三个读数各自的测量误差独立，共用的过程噪声仍让整体读数误差相关；用对角矩阵代替这里的协方差会遗漏这条联系。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 给定第一分量，所有读数有同一个均值，正态似然中与状态有关的部分可以用样本均值 $\bar Y$ 概括（围绕 $\bar Y$ 的残差平方和只依赖数据）。故等价于一次观测 $\bar Y=X_{0,1}+\bar V$，而 $\operatorname{Var}(\bar V)=1/N$。先验下 $X_{0,2}$ 的方差是 $2$，与 $\bar Y$ 的协方差为 $1$，$\bar Y$ 的方差是 $2+1/N$。由第二章定理 2.1，
$$
\operatorname{Var}(X_{0,2}\mid Y_1,\ldots,Y_N)=2-\frac{1}{2+1/N}
\longrightarrow\frac32.
$$
这次减掉的部分来自先验中的相关性。确定性地只知道第一坐标，不会排除将第二坐标改成其他值；所有读数仍与第二分量的任意改动无关。因此第二个方向不变成可观测，后验方差也没有趋于零。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 令 $\bar k=(N-1)/2$。将时间坐标换成 $k-\bar k$ 后，拟合中的常数列与时间列正交（$\sum_k(k-\bar k)=0$）。所以正规方程直接给出
$$
\widehat x_{0,2}=\frac{\sum_{k=0}^{N-1}(k-\bar k)Y_k}
{\sum_{k=0}^{N-1}(k-\bar k)^2}.
$$
这里分母用等差平方和计算为 $N(N^2-1)/12$。独立同方差误差使分子的方差等于 $r$ 乘分母，故估计方差为 $12r/[N(N^2-1)]$。当 $N=2$，两个偏移为 $-1/2,1/2$，分母为 $1/2$，所以估计就是 $Y_1-Y_0$，方差为 $2r$，与两次独立误差直接作差一致。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 对所给参数，预测方差为 $p+1$，增益和更新后的方差恰好都等于 $(p+1)/(p+2)$：因为两公式里的乘数 $r$ 与 $h$ 在这里都为 $1$。所以 $K_*=p_*=(\sqrt5-1)/2$。从零出发依次迭代，
$$
p_1=\frac12,\qquad p_2=\frac35,\qquad p_3=\frac8{13}.
$$
定理 5.2 中 $D(p_*)=p_*+2$、$h^2q+r=2$、$a^2r^2=1$，故统一几何因子是 $1/[2(p_*+2)]$。这因子控制方差到固定点的误差，并不是该模型的增益；两者有不同的计算来源。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 此时 $a^2=4$，令 $u_k=1/p_k$。若 $p_0>0$，命题 5.4 给出 $u_{k+1}=u_k/4+1$。累加得
$$
u_k=4^{-k}p_0^{-1}+\frac43(1-4^{-k}),\qquad
p_k\longrightarrow \frac34.
$$
若 $p_0=0$，由于过程无噪声且初始状态已经确定，每步预测方差和更新方差仍为零，倒数递推不适用。因此同一模型具有两个非负固定点；趋于正稳态的断言需要严格正的初值，不能把正过程噪声时的任意初值结论搬过来。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** $h=0$ 时滤波器没有观测修正。对第一个参数组，
$$
p_k=4(1/4)^k+\frac43\bigl(1-(1/4)^k\bigr)
=\frac43+\frac83\,4^{-k}\longrightarrow\frac43.
$$
对第二个参数组，初值为零，每步仍加入方差为一的噪声，并把旧方差乘四，故
$$
p_k=\sum_{j=0}^{k-1}4^j=\frac{4^k-1}{3}\longrightarrow+\infty.
$$
区别是无读数的动力是否衰减旧扰动，而不是观测矩阵的区别。第一个系统乘子平方为 $1/4$，扰动贡献的几何和有限；第二个平方为四，早期扰动会持续放大。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 假设当前协方差为对角矩阵。因为 $A,Q$ 对角，预测协方差仍为 $\operatorname{diag}(p^{(1)}+1,b^2p^{(2)}+1)$。$H$ 只取第一项，更新公式减去的矩阵仅在第一对角元可能非零，所以更新后的协方差依然对角。初值为零，归纳可知始终如此。

第一项恰按例 5.3 的标量映射变化，从零趋于 $(\sqrt5-1)/2$，而 $b$ 从未进入这个递推。第二项满足 $p^{(2)}_{k+1}=b^2p^{(2)}_k+1$，故 $b=1/2$ 时从零按 $\tfrac43(1-4^{-k})$ 增长到 $4/3$，$b=2$ 时为 $(4^k-1)/3$，趋于无穷。两个状态方向在协方差中一直没有耦合，所以第二方向的不同长期行为不会影响第一方向的滤波。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 固定 $p$ 时，记 $s=a^2p+q$，写 $F=rs/(h^2s+r)$。对 $s$ 的导数是 $r^2/(h^2s+r)^2>0$，故增大 $q$ 严格增大 $F(p)$。对 $r$ 的导数是 $h^2s^2/(h^2s+r)^2$，在 $h\ne0$、$q>0$ 下也严格为正。设旧固定点为 $p_*$，静态参数改变后的映射与固定点为 $\widetilde F,\widetilde p_*$，那么
$$
\widetilde F(p_*)>F(p_*)=p_*.
$$
按定理 5.2 证明中的符号判据，$\widetilde F(p)>p$ 恰在 $0\le p<\widetilde p_*$ 成立。所以 $p_*<\widetilde p_*$。严格的 $r$-单调性用到了 $h\ne0$ 且 $s>0$；$q>0$ 保证后一个条件在所有 $p\ge0$ 上成立。若去掉正过程噪声或有效观测，是否仍有唯一稳态须区分命题 5.4 的情形。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** $X+R=\begin{pmatrix}3&1\\1&4\end{pmatrix}$，逆为 $\begin{pmatrix}4&-1\\-1&3\end{pmatrix}/11$。按式 (6.1)、(6.3) 得
$$
K_X=\frac1{11}\begin{pmatrix}7&1\\2&5\end{pmatrix},
\quad S_R(X)=K_XR=\frac1{11}\begin{pmatrix}7&2\\2&10\end{pmatrix},
\quad F(X)=\frac1{11}\begin{pmatrix}32&12\\12&21\end{pmatrix}.
$$
$K_X$ 不对称；$S_R(X)$ 和 $F(X)$ 都是协方差，且由算式可见对称。反过来相乘 $RK_X=\begin{pmatrix}7&1\\4&10\end{pmatrix}/11$，与 $K_XR$ 不同。不能把标量公式里通常无关紧要的乘法次序原样搬到矩阵。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 从零协方差迭代时各矩阵始终对角，所以由定理 6.2，这个迭代得到的唯一稳态也是对角的。第一方向因 $a=0$，预测方差每次都是 $2$，校正后是 $2\cdot3/(2+3)=6/5$。第二方向的预测方差 $p$ 满足 $p=1+p/(p+1)$，等价于 $p^2-p-1=0$。取正根 $p=(1+\sqrt5)/2$，校正后为 $p/(p+1)=p-1$。所以
$$
P=\operatorname{diag}(2,p),\quad S_R(P)=\operatorname{diag}(6/5,p-1),\quad B_P=\operatorname{diag}(0,1/(p+1)).
$$
任何其他初始半正定协方差都趋向同一个固定点；从零开始只是识别该固定点的办法，不是初值限制。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 将 $X_0$ 作正交对角化，$F(X)=4[X-X(X+I)^{-1}X]$ 保持其对角方向，每个初始特征值满足 $p_{k+1}=4p_k/(1+p_k)$。零初值永远是零；若 $p_0>0$，取倒数得 $p_{k+1}^{-1}=p_k^{-1}/4+1/4$，故倒数趋向 $1/3$，原特征值趋向 $3$。于是极限为 $3\Pi_{\mathrm{ran}(X_0)}$，其中 $\Pi$ 表示欧氏正交投影。不同初值支撑空间可给出不同固定点，至少 $0$、$3I$ 都固定。

原证明中从 $0$ 出发不能再得到严格正定的下界；而且在零方向上 $B_P$ 的传播因子是 $2$，不能由式 (6.7) 推出严格收缩。故用双边传播证明固定点差消失的那一步不再适用。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 对固定的 $X\succeq0$，若 $R$ 增大，则 $(X+R)^{-1}$ 按定理证明中的取逆次序反向变化。从式 (6.1)，$S_R(X)$ 按矩阵次序不减。由命题 6.1，它对 $X$ 也不减。两个模型从零迭代，逐步比较得第二个协方差始终不小于第一个，取极限即 $P_2\succeq P_1$。于是
$$
P_2-P_1=(Q_2-Q_1)+A[S_{R_2}(P_2)-S_{R_1}(P_1)]A^{\mathsf T}
\succeq Q_2-Q_1 .
$$
若 $A=0$ 且 $Q_1=Q_2$，两预测稳态恒等于共同的 $Q$，无论 $R$ 变化多少。所以只增加读数噪声不一定严格改变预测协方差。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 令 $C=P^{-1/2}B_P P^{1/2}$。由式 (6.7)，$CC^{\mathsf T}\preceq I-P^{-1/2}QP^{-1/2}$。对任意单位向量 $z$，
$$
z^{\mathsf T}P^{-1/2}QP^{-1/2}z
\ge\lambda_{\min}(Q)\|P^{-1/2}z\|^2
\ge\frac{\lambda_{\min}(Q)}{\lambda_{\max}(U)} .
$$
最后一步由 $P\preceq U$ 及 $\lambda_{\max}(P)\le\lambda_{\max}(U)$。因此 $\|C\|_2^2=\lambda_{\max}(CC^{\mathsf T})$ 满足题给上界，且上界严格小于 $1$。若 $A=0$，实际 $B_P=0$、$U=P=Q$，此上界为 $1-\lambda_{\min}(Q)/\lambda_{\max}(Q)$；仅在 $Q$ 是正倍数的单位矩阵时取零。这个粗界比直接用 $B_P=0$ 少用了一些信息。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 式 (7.1) 的 $(i,j)$ 项为 $(1-b_i b_j)Z_{ij}=W_{ij}$。所以
$$
Z=\begin{pmatrix}4/3&6/5\\6/5&0\end{pmatrix}.
$$
第一方差项每轮按 $b_1^2=1/4$ 传播，累计倍率为 $1/(1-1/4)=4/3$；两方向之间的协方差每轮按 $b_1 b_2=1/6$ 传播，倍率为 $6/5$。右端 $W$ 是一个有正有负方向的微小改动，并不需要自身是协方差。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 预测稳态方差的方程是 $p=q+rp/(p+r)$，故 $p^2-qp-qr=0$，从而
$$
p=\frac{q+\sqrt{q^2+4qr}}2.
$$
求导再代入 $q=r=1$，得 $p_q=(p+1)/\sqrt5$、$p_r=1/\sqrt5$，其中 $p=(1+\sqrt5)/2$。式 (7.4) 给 $p_q=1/(1-B^2)$ 与 $p_r=K_P^2/(1-B^2)$。此时 $B=1/(p+1)$、$K_P=p/(p+1)$，且 $p^2=p+1$，有
$$
(p+1)^2-1=3p+1=(p+1)(2p-1)=(p+1)\sqrt5.
$$
将这个分母代入两个导数式，恰得正根求导的相同结果。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 式 (6.1) 对 $X,R$ 同比例放大是一次齐次的，即 $S_{cR}(cX)=cS_R(X)$，$c>0$。所以改用 $cQ,cR$ 时，$cP$ 满足新固定点式，且由唯一性确是新稳态。对 $c=1+t$ 求一阶项，得导数 $P$。

另一方面，式 (7.4) 的右端取 $W=Q+A K_P R K_P^{\mathsf T}A^{\mathsf T}$，正好是式 (6.7) 中的 $P-BPB^{\mathsf T}$。按式 (7.1) 取前 $N$ 项，望远镜消去后得 $P-B^N P(B^{\mathsf T})^N$；由式 (6.6) 最后一项趋于零。这从级数也核对了导数为 $P$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 旧残差 $E=W-\widetilde Z+\mathcal L(\widetilde Z)$，故更新等于 $\widetilde Z^+=\widetilde Z+E$。再代入残差定义得到
$$
E^+=W-\widetilde Z-E+\mathcal L(\widetilde Z)+\mathcal L(E)
=\mathcal L(E).
$$
每步残差的 $P$ 范数至多乘 $\rho^2=1/4$，所以两步后至多 $(1/4)^2\cdot(3/100)=3/1600$。由式 (7.3)，对应解误差至多 $(3/1600)/(1-1/4)=1/400$。这个保证不需要事先知道精确解。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 由于 $B^2=0$，式 (7.1) 只余两项，$Z=I+BB^{\mathsf T}=\operatorname{diag}(1+c^2,1)$。尽管 $B$ 两个特征值都是零，单步仍可能把第二方向的误差放大到第一方向上，至第二步才消失。因此仅看特征值不能限制未经换尺度的欧氏敏感性大小。

取 $P=\operatorname{diag}(p,1)$、$p>2c^2$、$R=I$。这时 $I-K_P=\operatorname{diag}(1/(p+1),1/2)$，取 $A=\begin{pmatrix}0&2c\\0&0\end{pmatrix}$ 就得到所求 $B$。且 $S_R(P)=\operatorname{diag}(p/(p+1),1/2)$，$AS_R(P)A^{\mathsf T}=\operatorname{diag}(2c^2,0)$。取 $Q=\operatorname{diag}(p-2c^2,1)\succ0$ 即使 $P$ 满足固定点方程。于是该例可以出现在定理的条件内；加权 $P$ 范数下的严格收缩并没有被违反。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** $B_L=\operatorname{diag}(0,1/2)$，而 $G_L=I_2+LL^\top=\operatorname{diag}(13/4,1)$。第一方向在稳态级数里只有 $j=0$ 的贡献 $13/4$，第二方向的贡献为 $\sum_{j\ge0}(1/4)^j=4/3$，所以 $U=\operatorname{diag}(13/4,4/3)$。$4U=\operatorname{diag}(13,16/3)\succeq 5I_2$，又由命题 8.2 是上解，故可以压住全过程。这个上界不需要把固定增益当成最优增益。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 第二坐标从零开始，每步增加一个独立的 $N(0,1)$；由于状态转移、噪声和初值在两轴间都没有耦合，第一坐标的观测完全不包含它。它的预测方差恰为 $k$。另一方面 $H e_2=0$、$A e_2=e_2$，所以对任意 $L$ 都有 $(A-LH)e_2=e_2$，特征值 $1$ 无法移动。这说明无二阶收缩不是观测增益选得不好。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 代入得 $B_L=\bigl(\begin{smallmatrix}-1&1\\-1&1\end{smallmatrix}\bigr)$，直接相乘得到 $B_L^2=0$，所以两个特征值都为 $0$，确为 Schur 稳定。无噪声时，写 $x_0=(u,v)^\top$，前两个读数是 $y_0=u$、$y_1=u+v$，因此 $v=y_1-y_0$。一个方向没有单时刻的直接读数，不等于没有跨时刻的信息。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** $H=0$，所以任何观测都只包含独立观测噪声，最优增益为零，$\Phi(X)=AXA^\top+I_2$。$U=\operatorname{diag}(4/3,9/8)$ 来自两个几何级数 $\sum_{j\ge0}(1/4)^j,\sum_{j\ge0}(1/9)^j$。从 $0$ 出发，第 $k$ 次递推只累加前 $k$ 项，故为 $\frac43(1-4^{-k})$ 和 $\frac98(1-9^{-k})$。此模型完全没有状态读数，仍能给误差有限上界。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 对下界，$\Phi(X)\preceq\Omega_{L_Y}(X)$，且 $\Phi(Y)=\Omega_{L_Y}(Y)$；相减得 $\Phi(Y)-\Phi(X)\succeq B_Y(Y-X)B_Y^\top$。上界反过来取 $L_X$，此时 $\Phi(Y)\preceq\Omega_{L_X}(Y)$、$\Phi(X)=\Omega_{L_X}(X)$，相减取得另一个方向。若 $A=0$，则对任意半正定 $X$ 都有 $\Phi(X)=Q$，取 $X=0,Y=I$ 就有 $X\prec Y$ 但像完全相同。这不破坏保序性，保序不一定保留严格不等式。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** $(A,H)$ 可检测，例如 $L=(1,0)^\top$ 给误差矩阵 $\operatorname{diag}(0,1/2)$。直接寻找对角候选 $P=\operatorname{diag}(p,s)$，有 $p=1+p/(1+p)$ 及 $s=1+s/4$，得到 $p=(1+\sqrt5)/2$、$s=4/3$。对应 $B_P=\operatorname{diag}(1/(1+p),1/2)$。对角结构这里只用于找出一个固定点；定理 9.2 说明所有半正定初值，包括有非零交叉项的初值，都收敛到它。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 设 $P=\operatorname{diag}(p,s)$，固定点方程化成 $p=1+p/[4(p+1)]$、$s=s$，所以所有对角半正定固定点是
$$
P=\operatorname{diag}\!\left((1+\sqrt{65})/8,\ s\right),\qquad s\ge0 .
$$
第二个方向不受观测、也没有过程噪声，既不增长也不遗忘已有的方差。虽然它让 $(A,H)$ 不可检测，但 $Q$ 只有半正定；证明里利用 $Q\succ0$ 得到的严格收缩不再成立，因此不构成对定理的反例。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** $S_X=2,S_Y=3$，预测增益依次为 $(1/2,0)^\top,(2/3,1/3)^\top$，所以
$$
B_X=\begin{pmatrix}1/2&0\\0&1\end{pmatrix},\qquad
B_Y=\begin{pmatrix}1/3&0\\-1/3&1\end{pmatrix}.
$$
由 Riccati 公式，$\Phi(X)-I_2=\bigl(\begin{smallmatrix}1/2&0\\0&2\end{smallmatrix}\bigr)$，$\Phi(Y)-I_2=\bigl(\begin{smallmatrix}2/3&1/3\\1/3&5/3\end{smallmatrix}\bigr)$。相减得到 $\bigl(\begin{smallmatrix}-1/6&-1/3\\-1/3&1/3\end{smallmatrix}\bigr)$，直接把 $X-Y=\bigl(\begin{smallmatrix}-1&-1\\-1&0\end{smallmatrix}\bigr)$ 放进 $B_X(X-Y)B_Y^\top$ 也得到该矩阵。$B_X$ 与 $B_Y$ 在这个例子并不相同。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** $\Phi(X)=1+X/(1+X)$，故 $P=(1+\sqrt5)/2$。固定后的传播系数为 $B_P=1/(1+P)$。由于初始误差 $3$ 非负，固定增益的一侧比较给
$$
0\le X_k-P\le \frac{3}{(1+P)^{2k}}.
$$
每步的方差比较因子是 $(1+P)^{-2}$，不是均值误差使用的 $(1+P)^{-1}$。也可直接由 $\Phi(X)-\Phi(P)=(X-P)/[(1+X)(1+P)]$ 和 $X_k\ge P$ 复核上界。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 对任意 $X\succeq0$，新创新协方差是 $S'_X=c^2 S_X$，因此新增益为 $L'_X=c^{-1}L_X$。条件协方差公式中的两个 $c$ 被中间的 $c^{-2}$ 抵消，所以 $\Phi'=\Phi$，固定点相同；$A-L'_P H'=A-L_P H$。均值更新里拟合误差换成 $y'_k-H'\widehat x_k=c(y_k-H\widehat x_k)$，正好与增益的 $c^{-1}$ 抵消。读数单位变化没有给滤波器增减任何信息。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** $A_0=1/5+4/3=23/15$，$A_1=1/3+1/4=7/12$，$B_1=-2/3$；因此 $J=\begin{pmatrix}23/15&-2/3\\-2/3&7/12\end{pmatrix}$、$b^\top=(1/5,3/4)$。消去初态得 $D_1=7/12-(4/9)/(23/15)=27/92$。滤波预测方差 $4\cdot5+3=23$，测量精度 $1/4$，故最终滤波精度 $1/23+1/4=27/92$，与 $D_1$ 一致。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 对角块 $2,3,2$，次对角都是 $-1$，$b^\top=(0,1,2)$。由 (10.3) 得 $D_0=2,D_1=5/2,D_2=8/5$，且 $\widetilde b_0=0,\widetilde b_1=1,\widetilde b_2=2+(2/5)=12/5$。先除得 $m_2^\ast=3/2$，回代得 $m_1^\ast=(1+3/2)/(5/2)=1$、$m_0^\ast=1/2$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** $F_k=0$ 使该转移项变为 $\|x_k\|_{Q_k^{-1}}^2$，不连 $x_{k-1}$。原式只连相邻时刻，这唯一跨段项消失后，目标写成关于 $x_0,\ldots,x_{k-1}$ 与 $x_k,\ldots,x_T$ 的两项之和。精度矩阵分块对角，逆仍分块对角；正规化后的后验也因子分解，两段的所有交叉协方差均为零。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 剩下的状态二次型只有 $\sum_t(z_t-z_{t-1})^2$；取所有 $z_t=1$ 的非零向量便为零。所以精度只有半正定。删初态残差相当于不给初态任何归一化约束，整体平移方向的积分发散，不能当成一个正常的非退化高斯先验。原来的正定初态项专门去掉这种零方向。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 新项是 $(y_\star-x_0-x_2)^2/R_\star$。它给 $J_{00},J_{22},J_{02},J_{20}$ 各加 $1/R_\star$，给 $b_0,b_2$ 各加 $y_\star/R_\star$，并给常数加 $y_\star^2/R_\star$。原先 $J_{02}=0$，现在不再为零，按时间顺序的块三对角结构消失；虽然模型仍是高斯正定，却不能照抄原递推。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $\Sigma_{22}=5/8$；$\Sigma_{12}=(2/5)(5/8)=1/4$，$\Sigma_{11}=2/5+(4/25)(5/8)=1/2$。再得 $\Sigma_{01}=(1/2)(1/2)=1/4$，$\Sigma_{00}=1/2+(1/4)(1/2)=5/8$，$\Sigma_{02}=(1/2)(1/4)=1/8$。因此 $D_0^{-1}=1/2$、$D_1^{-1}=2/5$ 都比对应边际方差小，只有 $D_2^{-1}$ 等于末项方差。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** $A_0=1/2+4/3=11/6$，$A_1=1/3$，$B_1=2/3$，所以 $L_1=4/11,\ D_1=1/3-(4/11)(2/3)=1/11$。末项方差 $11$，交叉为 $-(4/11)11=-4$，初态方差 $6/11+(4/11)^2\cdot11=2$。因 $H_1=0$，观测只看到独立的 $V_1$，不改分布；直接传播也给 $\operatorname{Var}X_1=4\cdot2+3=11$ 和 $\operatorname{Cov}(X_0,X_1)=-2\cdot2=-4$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 创新方差积为 $3(8/3)=8$，对应指数中的标准化平方和为 $1^2/3+(4/3)^2/(8/3)=1/3+2/3=1$。两份标量密度相乘，得到 $e^{-1/2}/(2\pi\sqrt8)$，与块主元办法一致。第二个创新是从第一条读数修正后的预测再减，不等于原始的第二条读数。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 预测读数均值 $H_1F_1m_0=2$，预测读数方差 $H_1^2(F_1^2P_0+Q_1)+R_1=27$，所以在 $y_1=3$ 的密度为 $e^{-1/54}/\sqrt{54\pi}$。块分母的行列式乘积为 $5\cdot3\cdot4\cdot(23/15)\cdot(27/92)=27$。式 (11.2) 的根号外还乘 $(2\pi)^{-1/2}$，正好给同样的归一化。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** $J$ 只取决于模型的 $F,H$ 与协方差；换读数不会改变 $D,L$、边际与交叉协方差、或行列式分母。新读数给 $b=0,c=0$，故新指数为零；旧读数的指数为 $-1/2$。因此新密度除以旧密度等于 $e^{1/2}$，但这不是任何一个状态后验方差的变化。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 未看读数时，状态向量 $(X_0,X_1)^\top$ 的协方差为 $\begin{pmatrix}1&1\\1&2\end{pmatrix}$，它与 $Y_1$ 的交叉协方差是 $(1,2)^\top$，读数方差是三。高斯条件化给平滑均值 $(2/3,4/3)^\top$，协方差为
$$
\begin{pmatrix}1&1\\1&2\end{pmatrix}
-\frac13\begin{pmatrix}1&2\\2&4\end{pmatrix}
=\begin{pmatrix}2/3&1/3\\1/3&2/3\end{pmatrix}.
$$
状态残差 $X_1-X_0$ 的条件均值为 $2/3$、条件方差为 $2/3$，观测残差 $2-X_1$ 的条件均值和方差也恰为这两个数。因此 $Q^\mathrm{new}=R^\mathrm{new}=4/9+2/3=10/9$。新旧观测方差为 $29/9$ 与 $3$。在固定 $y=2$ 下，去除常数的观测对数密度是 $-(\log s+4/s)/2$，它在 $s<4$ 时递增，故此次似然上升。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 状态残差的条件均值是 $3-2\cdot1=1$，而条件方差为 $5+2^2\cdot1-2\cdot2\cdot2=1$。因此二阶矩是 $1^2+1=2$。不计相邻协方差时，会把方差错算成 $5+4=9$，得到二阶矩 $10$。误差很大，是因为 $X_t$ 和 $2X_{t-1}$ 的变化方向往往相同。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 给定的矩阵特征值均正（迹为五、行列式为五），所以无结构约束时直接取该矩阵。若 $Q=\operatorname{diag}(q_1,q_2)$，则相应目标的负倍数为 $\log q_1+3/q_1+\log q_2+2/q_2$；乘上对角逆时，残差二阶矩的非对角元素不进入迹。分别求导后得到唯一最小点 $q_1=3,q_2=2$，故更新为 $\operatorname{diag}(3,2)$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** 观测残差始终等于 $y_1-H_1X_1=0$，所以 $S_R=0$。与 $R$ 相关的目标项是 $-\frac12\log R$，在正半轴上严格递减，$R\downarrow0$ 时无界增大，因而没有内部最优值。若约束为 $R\ge r$，同一单调性给最优值 $R^\mathrm{new}=r$，不能把零当成正定更新。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** 按旧后验计算，两份后验的对数密度比是 $[(x-1)^2-x^2]/2=1/2-x$，其期望为 $1/2$。因条件期望目标改变量为零，观测对数似然上升 $1/2$。若该目标下降，观测对数似然的变化还需加上非负 KL；只有当下降超过这笔 KL 时才会下降，故仅凭条件期望目标下降不能断言。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解。** 非零的第一滞后使辨识公式可用。$a=\gamma_2/\gamma_1=-1/2$，而 $S=\gamma_1^2/\gamma_2=4$，于是 $Q=(1-1/4)4=3$、$R=5-4=1$。模型还要求 $\gamma_3=a^3S=-1/2$，这是可以用其他滞后进一步检查的约束。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解。** 可取 $(0,1,2)$、$(0,2,1)$ 和 $(1/2,0,3)$。前两组的状态是独立的新过程噪声，方差分别为一和二，与测量方差相加都为三；最后一组在平稳初值下状态恒为零，尽管其递推系数不为零。三者的所有非零滞后协方差均为零，共享方差三的独立中心高斯观测分布。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解。** 将状态乘二，状态递推系数仍为 $1/2$，过程方差乘四变为三，载荷变为 $1/2$，测量方差仍为二。新状态平稳方差为 $3/(1-1/4)=4$，进入观测协方差时乘载荷平方 $1/4$，所以观测的状态尺度仍为一。两组都有 $\gamma_0=3$、$\gamma_k=(1/2)^k$（$k\ge1$），读数不能区分这两个状态单位。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解。** 取 $r=1$，条件左端为 $2(1/5)(1/10)/(1-1/10)=2/45<1/2$。因此
$$
D_{\mathrm{KL}}(P'\|P)\le
\frac{200(1/5)^2(1/10)^2}{1-1/100}=\frac8{99},
\qquad
\operatorname{TV}(P',P)\le\sqrt{\frac4{99}}=\frac2{\sqrt{99}}.
$$
这些是可保证的上界；不是实际分布距离必定取得的等号。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解。** 当 $\alpha>0$ 时，$a_n\to0$ 且 $na_n^2=n^{-2\alpha}\to0$。对固定的方差分配差及正下界 $r$，定理条件最终成立，KL 再到总变差都趋零。任一规则的两类误判之和至少为 $1-\operatorname{TV}$，所以不可能同时趋零。若 $\alpha=0$，则 $na_n^2=1$，KL 的上界只给一个有限常数，不再趋零；仅凭此上界不能推出相同的总变差结论。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1。** $FS=\begin{pmatrix}1&2\\0&2\end{pmatrix}$ 已满行秩，拼上 $U$ 后仍满行秩；因此过程噪声不必有两条独立方向。因子表的乘积给协方差 $\begin{pmatrix}6&4\\4&4\end{pmatrix}$。正对角的下三角因子为 $\begin{pmatrix}\sqrt6&0\\4/\sqrt6&2/\sqrt3\end{pmatrix}$，直接相乘可核对，对角正性使它恰是薄 QR 的转置因子。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2。** 预测读数方差为 $4+1=5$，故 $S_y=\sqrt5$；交叉协方差为 $4$，故 $C=4/\sqrt5$。由联合下三角因子最下行的平方范数应为 $4$，后验因子为 $\sqrt{4-16/5}=2/\sqrt5$。标准化创新为 $(3-1)/\sqrt5=2/\sqrt5$，后验均值为 $1+(4/\sqrt5)(2/\sqrt5)=13/5$。这些块也可直接乘回 $\begin{pmatrix}5&4\\4&4\end{pmatrix}$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3。** 三角求解给 $z=(1,-2)^\top$，平方范数为 $5$。对数密度为 $-\log(2\pi)-\log6-5/2$。两个中心标量读数分别有标准差 $2,3$，其密度在 $2,-6$ 上相乘为 $(2\pi)^{-1}(2\cdot3)^{-1}\exp(-(1+4)/2)$，取对数一致。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4。** 由于 $D$ 可逆，$DY=Dy$ 和 $Y=y$ 表示同一测量信息；可直接检验定理 14.2 给出的条件律，在逆变换后的读数处相同。对密度而言，若原密度为 $f$, 则变换后在 $u$ 处为 $f(D^{-1}u)/|\det D|$，故在 $u=Dy$ 的对数差为 $-\log|\det D|$。虽然三角因子通常变了，预测读数的 Mahalanobis 平方未变；变的是密度坐标体积。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5。** 精确方差是 $t^2/(1+t^2)$，正平方根是 $t/\sqrt{1+t^2}$。$2^{-60}$ 小于相邻于 $1$ 的较大二进制 64 位数与 $1$ 的间距之半；所以 $1+t^2$ 舍入成 $1$，直接表达式随即给出错误的零。真正的因子是接近 $2^{-30}$ 的正数。这个例子说明相减表达式的损失，不是对任何 QR 实现作误差上界承诺。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1。** $A=(1,1)$，其行方向是 $(1,1)^\top/\sqrt2$，唯一正奇异值为 $\sqrt2$；零空间方向取 $(1,-1)^\top/\sqrt2$。$B=I$，所以条件均值 $(y/2,y/2)^\top$，后验因子是一列 $(1,-1)^\top/\sqrt2$，协方差 $\tfrac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$。因子列空间加上均值得后验支撑，正是直线 $x_1+x_2=y$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2。** 看到支持内这个读数就确定 $X=a$，条件方差为零。$A=(1,2)^\top$ 的正奇异值为 $\sqrt5$，单位方向为 $(1,2)^\top/\sqrt5$；读数 $(a,2a)$ 在该方向上的坐标是 $\sqrt5 a$。以弧长为测度的密度因此是 $(2\pi)^{-1/2}e^{-a^2/2}/\sqrt5$。参数坐标 $a$ 增长 $da$，对应弧长增长 $\sqrt5\,da$，所以相对于两种测度的密度差这个 Jacobian。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3。** $Y=\nu$ 几乎必然，$X$ 的条件分布在这一读数下不改变，仍是 $\mathcal N(m,BB^\top)$。支撑是单点，创新秩为零。对不等于 $\nu$ 的数值，直接代入伪逆仍会形式上得到原均值与原协方差，因为 $S_y^+=0$；但此数据在模型下不可能发生，伪逆只是忽略了它在不可达方向的残差，不是条件更新。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4。** 读数协方差在 $(1,1)^\top/\sqrt2$、$(1,-1)^\top/\sqrt2$ 上的特征值分别为 $2+t^2,t^2$。读数差方向坐标为 $(a-b)/\sqrt2$，其 Gaussian 因子含 $\exp(-(a-b)^2/(4t^2))$，当 $a\ne b$ 时比归一化中的 $1/t$ 衰减更快，故二维密度趋于零。$X$ 只和和方向关联；用普通条件公式，均值是 $(a+b)/(2+t^2)$，趋于 $(a+b)/2$。这只是加噪声模型的后验极限，不是无噪声模型对同一读数的后验：无噪声模型根本不能产生 $a\ne b$ 的读数。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5。** 联合读数的协方差是 $\begin{pmatrix}2&1\\1&2\end{pmatrix}$，$X$ 与读数的交叉协方差为 $(0,1)$，故后验均值 $(-y_1+2y_2)/3$，方差 $1-2/3=1/3$。也可注意观测矩阵的零空间为 $(1,-1,1)^\top/\sqrt3$ 张成，从其第三坐标平方直接读出方差 $1/3$。先用 $Y_1$ 更新，得 $Z_2\mid y_1$ 均值 $y_1/2$、方差 $1/2$，独立于 $Z_3$；第二次读数 $Y_2$ 因而等于 $Z_3$ 加上均值 $y_1/2$、方差 $1/2$ 的独立读数误差。对它作标量更新得均值 $(2/3)(y_2-y_1/2)$、方差 $1-2/3=1/3$，两种路径一致。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** $m=1,M=9$ 给 $\rho=(9-1)/(9+1)=4/5$，$q=(3-1)/(3+1)=1/2$，$D=1+1/3=4/3$。距离为四时，几何级数界为 $(4/5)^4=256/625$，Chebyshev 界为 $(4/3)(1/2)^4=1/12$。两者都只是上界；后者保留了更小的指数底数，从这个距离起已更强。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** 每个矩阵因子最多移动 $w$ 个块，故 $(A^k)_{ij}=0$ 当 $|i-j|>kw$。因此（16.2）在第 $(i,j)$ 块的首个可能非零次数至少为 $\lceil |i-j|/w\rceil$，求同一个尾和得
$$
\|(J^{-1})_{ij}\|_{\mathrm{op}}\le Dq^{\lceil |i-j|/w\rceil}.
$$
在对角仍用 $\|J^{-1}\|\le1/m$。指数的单位是能跨越给定距离的**最少步数**；将距离减去 $w$ 不等于这一步数，因而不能从带宽传播推导出来。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 直接解三个线性方程组（或求伴随矩阵），有
$$
J^{-1}=\tfrac14
\begin{pmatrix}3&2&1\\2&4&2\\1&2&3\end{pmatrix}.
$$
设 $u=J^{-1}e_2$，则 $K u=e_2+2e_2 u_2=(1+2u_2)e_2$，故 $K^{-1}e_2=u/(1+2u_2)$。将这个列向量代回逆之差恒等式，得 $K^{-1}-J^{-1}=-2uu^{\mathsf T}/(1+2u_2)$。此处 $u_2=1$、$u_1=u_3=1/2$，所以第 $(1,3)$ 条目为 $1/4-(2/3)(1/2)^2=1/12<1/4$。增加中心精度的作用传到两个端点，大小由两条原协方差的积控制。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 尾项的算子范数至多 $2(\sqrt{mM})^{-1}\sum_{k\ge r+1}q^k=Dq^{r+1}$，因为所有 $T_k(A)$ 的算子范数至多一。截断部分是 $J$ 的至多 $r$ 次多项式（$A$ 与 $J$ 相差一次仿射变换），故不能连接距源超过 $r$ 的时刻。若源在第 $s$ 块，只可能触及满足 $|i-s|\le r$ 且处于轨迹范围的块。真正的逆作用在其余时刻未必为零，但全向量范数误差也至多 $Dq^{r+1}\|h\|$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** 相邻差平方和非负，故二次型下界为 $d\|u\|^2$。利用 $(u_{j+1}-u_j)^2\le2u_{j+1}^2+2u_j^2$ 并用零端点，上界为 $(4b+d)\|u\|^2$。所以 $d>0$ 时可用统一的 $[d,4b+d]$。当 $d=0$，取 $u_j=\sin(\pi j/(n+1))$；两端确为零，邻项相加为 $2\cos(\pi/(n+1))u_j$，故此向量的特征值 $2b(1-\cos(\pi/(n+1)))$ 趋零。最小特征值不超过该值，因此再长的有限链虽仍正定，也不会有共同的正下界。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 此时 $\sqrt{a^2-4b^2}=3$，$r=(a-\sqrt{a^2-4b^2})/(2b)=1/2$。在 $i=1,j=3$ 代入（17.1），得
$$
\frac{(1/2)^2}{3}\frac{(1-1/4)^2}{1-1/256}=\frac4{85}.
$$
直接展开得 $\det J_3=a^3-2ab^2=85$，对应的余子式为 $b^2=4$；除以行列式恰复现同一协方差。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 设 $u=r^{2i}$、$v=r^{2(n+1-j)}$、$w=r^{2(n+1)}$。由 $i\le j$ 得 $uv\ge w$，且 $0<u,v<1$。有限核与无限核的比为 $F=(1-u)(1-v)/(1-w)$。由于 $u+v-uv\ge\max(u,v)\ge w$，有 $F\le1$；又因 $1-w\le1$，有 $F\ge(1-u)(1-v)\ge1-u-v$。所给距离条件保证 $i,n+1-j\ge s$，所以 $0\le1-F\le u+v\le2r^{2s}$。在衰减底数固定时，边界影响与两点距边界而非彼此的距离相关。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 先有 $\operatorname{Cov}(S_i,S_j)=\min(i,j)/b$，因为共同的增量恰有 $\min(i,j)$ 个。再有 $\operatorname{Cov}(S_i,S_{n+1})=i/b$、$\operatorname{Var}(S_{n+1})=(n+1)/b>0$。由高斯条件协方差公式，
$$
\operatorname{Cov}(S_i,S_j\mid S_{n+1}=0)
=\frac{\min(i,j)}b-\frac{ij}{b(n+1)}
=\frac{i(n+1-j)}{b(n+1)}\quad(i\le j).
$$
这里用的是连续高斯变量的条件分布公式，不是把事件概率为零的条件直接写成概率比。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 令 $\kappa=\sqrt\gamma>0$。固定 $y$，在 $x<y$ 时核是 $\sinh(\kappa x)$ 的常数倍，在 $x>y$ 时是 $\sinh(\kappa(1-x))$ 的常数倍。各自满足二阶方程，分别于 $0,1$ 消失，且在 $x=y$ 的函数值相同。右导数减左导数为
$$
-\frac{\sinh(\kappa y)\cosh(\kappa(1-y))+\cosh(\kappa y)\sinh(\kappa(1-y))}
{\sinh\kappa}=-1.
$$
因此负二阶导含单位点源，别处没有源。$\gamma=0$ 时核左侧为 $x(1-y)$，右侧为 $y(1-x)$，同样满足零边界、连续、分段二阶导零，导数跳跃 $-y-(1-y)=-1$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** $dJ_n/da=I$，所以对乘积求导得到 $dJ_n^{-1}/da=-J_n^{-1}IJ_n^{-1}=-J_n^{-2}$。式（17.1）表明每个 $(J_n^{-1})_{ij}$ 都严格正，因此 $J_n^{-2}$ 的每项都是多个严格正乘积之和，故每项导数严格负。矩阵半正定序下下降本不能单独推出非对角元下降；这里还用到了标量齐次链逆矩阵的逐项正性。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

跨三步的均值是 $2^3(1/2)=4$；过程扰动的额外方差为 $1+4+16=21$，故预测方差为 $2^6\cdot1+21=85$，增益为 $85/(85+3)=85/88$。用实际残差 $2-4=-2$ 校正，
$$
\widehat x=4+\frac{85}{88}(-2)=\frac{91}{44},\qquad
P=\frac{3\cdot85}{3+85}=\frac{255}{88}.
$$
先前两步没有读数，故这三步中只有这一次均值校正，不是三次。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

$A_3=1$、$B_3=3$，测量后不动点满足 $x=2(x+3)/(x+5)$，移项为 $x^2+3x-6=0$。唯一正根是 $x_*=(\sqrt{33}-3)/2$。沿空档每步增加一份过程方差，故三条未来预测方差依次是 $x_*+1,x_*+2,x_*+3$；到第三步的测量实际收到时，方差更新后回到 $x_*$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

普通导数为
$$
F_1'(x)=\frac{100^2\cdot4}{(100+4x+1)^2},\qquad
F_1'(1)=\frac{40000}{11025}>1 .
$$
所以它不可能在整个正半轴上以通常距离作压缩。对数导数却是 $(4x/(4x+1))(100/(100+4x+1))$，至多 $100/101<1$。比较一个方差与另一个的差值和比较它们的对数差（比率），量度不同；不稳定的时间推移会放大前一种差值，并不抵消后一种尺度上的收缩。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

这里 $T_1(x)=4x$，更新为 $F_1(x)=4x/(1+4x)$。直接计算 $F_1(0)=0$、$F_1(3/4)=3/4$，所以两个初值各自始终不动，不会合并。$q=0$ 使 $m=rq/(r+q)=0$、$\kappa=r/(r+q)=1$；不仅失去严格压缩常数，零初值在更新后也仍没有进入对数坐标的正区间。定理 18.3 的关键前提不满足。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

没有报告恰表示 $Y\le0$。$Y\sim N(0,2)$ 且 $\operatorname{Cov}(X,Y)=1$，故 $\mathbb E(X\mid Y)=Y/2$。若 $Z\sim N(0,1)$，$\int_{-\infty}^0 z\,e^{-z^2/2}dz=-1$，除以正态常数与半边概率得 $\mathbb E(Z\mid Z\le0)=-\sqrt{2/\pi}$。于是
$$
\mathbb E(X\mid\text{没有报告})
=\tfrac12\mathbb E(Y\mid Y\le0)=-1/\sqrt{\pi}.
$$
若误按外部决定的缺测处理，均值仍预测为零，丢弃了这一次“沉默”所带来的信息。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

$A=4,u=1/5$，所以 $\zeta=\log5/\log4$。矩门槛 $4^s/5<1$ 等价于 $0<s<\log5/\log4$；等号仍不包括。$\log5/\log4$ 介于一和二之间，因此均方误差 $\mathbb E P_t$ 有统一上界，四阶误差（按正态四阶矩是 $3\mathbb E P_t^2$）则没有。差异来自长空档对高次幂的贡献更重。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

$u=1/4$，故 $uA=1$。对 $d<t$，每个年龄项的权重乘 $4^d$ 都等于 $3/4$，末项 $4^t u^t=1$，于是
$$
\mathbb E[4^{D_t}]=1+\frac34 t .
$$
定理 19.2 的两个正比例常数给出 $\mathbb E P_t$ 的 $t+1$ 量级。在双边平稳情形，不再有末端截断，年龄的各项贡献均是同一个正的常数倍，级数发散。因此每个有限时刻方差的平均可以有限，而平稳均值依然无穷。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

$D_3=0,1,2,3$ 的概率依次为 $1/2,1/4,1/8,1/8$，所以 $\mathbb E D_3=1/4+2/8+3/8=7/8$。测量后下界 $rq/(r+q)=4/3$，与启动一起比较得 $m_0=1,r_0=4$。因 $T_d(x)=x+2d$，有
$$
\frac{11}{4}=1+2\cdot\frac78\ \le\ \mathbb EP_3\
\le\ 4+2\cdot\frac78=\frac{23}{4}.
$$
这两个界没有使用年龄与最近一次更新方差之间的独立性。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

$A=1/4$，无读数递推的稳态方差是 $q/(1-A)=3/(3/4)=4$。任何年龄 $d$ 的预测为 $T_d(x)=4+(1/4)^d(x-4)$，是 $x$ 和 $4$ 的凸组合。每次测量后至多为 $r=2$，启动也是 $2$，故所有路径每时刻都满足 $P_t\le4$。即使再也没收到测量，过程扰动累加的权重是可求和的几何列，因此这里不会由长空档造成不断放大的方差。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

$uA=(1/10)4=2/5<1$，所以从定理 19.2 得 $\sup_t\mathbb E P_t<\infty$。任取整数 $d>M/q$，长度为 $d$ 的全失联区块仅计算过程扰动，就使末端方差至少为 $dq>M$。把记录划成互不相交的长度 $d$ 区块，各区块都是全失联的概率为 $10^{-d}>0$，因此至少一个出现的概率为一，甚至会出现无穷多次。一个确定时刻遇到这么长的空档概率很小，所以平均能控制；无限多次机会中是否遇到一次，是另一个问题。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 平衡进出流满足 $\pi_O/20=\pi_L/5$，加上总概率一，得 $\pi_L=1/5$。但留在 $L$ 的概率是 $Q=4/5$，所以 $\Pr(D_t\ge3)=(1/5)(4/5)^2=16/125$。取 $a=2$，均方误差对应 $s=1$、$z=4$，此处 $z\rho(Q)=16/5>1$，不一致有界。若失联独立且比例仍为 $1/5$，条件继续失联的概率便是 $1/5$，乘积为 $4/5<1$，故均方误差一致有界。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 乘行向量 $(2/5,2/5,1/5)$ 以 $K$ 得原行向量，三项和为一，故这是平稳分布。写 $Q=I/2+N$，其中 $N_{12}=1/4$ 为唯一非零元，有 $Q^k=2^{-k}(I+2kN)$。代入 (20.1) 给 $\Pr(D_t\ge d)=2^{-(d-1)}(d+2)/5$。尾求和给
$$
\mathbb E[2^{D_t}]=1+\sum_{d=1}^t(d+2)/5=1+\frac{t^2+5t}{10}.
$$
定理 20.2 将它与 $\mathbb E P_t^s$ 夹在固定正倍数内，故为二次量级；一次增长无法涵盖 $Q^k$ 的非对角项积累。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 在 $L_1,L_2$ 的顺序下 $Q=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，$Q^2=0$，故 $\rho(Q)=0$。对 $t\ge2$，$O,L_1,L_2$ 时的年龄分别为 $0,1,2$，平稳初相位使每种概率为 $1/3$。所以 $\mathbb E[4^{D_t}]=(1+4+16)/3=7$。失联确实连续两步，却从不超过两步；$P_t$ 的无测量放大最多经过有限步，故有时间一致方差上界。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 平衡的第 2、3 列给 $\pi_{L_1}=\frac34\pi_O,\ \pi_{L_2}=\frac32\pi_O$，归一化得 $(4,3,6)/13$。$Q=\operatorname{diag}(1/3,2/3)$，故
$$
\Pr(D_t\ge d)=\tfrac3{13}(1/3)^{d-1}+\tfrac6{13}(2/3)^{d-1}.
$$
此时 $A=9/4$，在 $s=1/2$ 有 $z=3/2$、$z\rho(Q)=1$，该矩恰在临界；尾求和成为
$$
\mathbb E[(3/2)^{D_t}]=1+\tfrac3{13}(1-2^{-t})+\tfrac3{13}t,
$$
所以方差的半阶矩按线性量级增长。$s=1$ 时两段尾的几何倍率分别为 $3/4,3/2$，后者主导，方差的一阶矩按 $(3/2)^t$ 量级发散。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 由 (20.3) 及尾求和，
$$
\mathbb ED_t\le\frac15\sum_{j=0}^\infty(j+3)2^{-j}
=\frac15(2+6)=\frac85 .
$$
此处 $R_0=\max(r,p_0)=3$，$|a|=1$ 时预测得到 $P_t\le3+2D_t$，故 $\mathbb E P_t\le31/5$。年龄尾由线性多项式乘 $2^{-d}$ 控制，任意固定正实指数的年龄矩都一致有限，因此所有正阶方差矩也都时间一致有界。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** $\mu=(1+3)/2=2$，故 $\Pr(\widehat G=1)=1/4$，$\Pr(\widehat G=3)=3/4$。后一情形的年龄 $0,1,2$ 等概率，所以混合后年龄概率分别为 $1/2,1/4,1/4$。因此 $\mathbb E4^D=1/2+(1/4)4+(1/4)16=11/2$。普通间隔的指数矩是 $(4+64)/2=34$，(21.4) 得 $(34-1)/(3\cdot2)=11/2$，一致。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 固定间隔的均值为 $2$；几何型普通间隔有 $\Pr(G>d)=2^{-d}$，故其均值为 $\sum_{d\ge0}2^{-d}=2$，两过程平衡观测概率均为 $1/\mu=1/2$。但当 $a=2$，一阶方差矩要检查 $\mathbb E4^G$。固定间隔时它为 $16$；几何型时 $\sum_{g\ge1}4^g2^{-g}=\sum_{g\ge1}2^g=\infty$，所以同样的平均频次下，前者均方误差有限，后者无限。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 年龄质量函数为 $(d+1)^{-5/2}/\mu$。$\sum d^s(d+1)^{-5/2}$ 收敛恰在 $s<3/2$，故 $|a|=1$ 时平稳方差一阶矩有限、二阶矩无限。若 $|a|>1$，年龄尾经积分夹逼与 $d^{-3/2}$ 相差固定正常数；而方差与 $A^D$ 相差固定正倍数。阈值 $x$ 对应年龄 $\log(x)/\log(A)+O(1)$，于是方差尾量级为 $(\log x)^{-3/2}$，所有正阶矩都发散。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 归一常数有限且严格为正，平均间隔也有限。要检查
$$
\mathbb E[(a^2)^{sG}]= C_\beta\sum_{g\ge1}4^{(s-1)g}g^{-\beta}.
$$
$s<1$ 时指数衰减使级数收敛，$s>1$ 时项不趋零，所以发散。$s=1$ 时退化为 $p$ 级数，恰在 $\beta>1$ 时有限。不同 $\beta$ 的普通间隔概率均满足 $\lim_{g\to\infty}p_g^{1/g}=1/4$，这个指数信息不能判定临界点的剩余多项式可积性。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 强制从观测点开始时，观测时刻是 $0,3,6,\ldots$，故 $D_t=t\bmod3$，分布是周期重复的三个不同点质量，不会收敛到一个固定分布。平衡时 $\widehat G=3$，在一个间隔内以同概率选年龄 $0,1,2$，从而任一时刻都具有这个年龄分布。两种启用方式下年龄始终不超过 $2$，且上次读数后的方差都在同一个固定有界区间内；至多两步的预测给确定的方差上界，所以所有固定阶的正矩都时间一致有界。分布是否收敛与矩是否一致有界是两回事。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

新息为一，方差 $D=3$。当前后验均值 $2/3$、方差 $2-4/3=2/3$。下一步交叉协方差 $B=5/2$，预测均值 $5/6$、方差 $2+2-(5/2)^2/3=23/12$。忽略相关后通常报 $P^++Q=8/3$、均值 $2/3$；这个 $8/3$ 是错误模型的报表。该错误均值在真实模型上的误差方差为 $23/12+(1/2)^2/3=2$，二者不能混称。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$\widetilde Q=Q-S^2/R=0$，且 $x_{t+1}=(A-1)x_t+y_t$。当前后验方差是 $P-P^2/(P+1)=P/(P+1)$。若 $A=2$，新状态是 $x_t+y_t$，已知 $y_t$ 后方差仍为 $P/(P+1)$。若 $A=1$，新状态恰等于当前读数，条件方差为零；虽然读数和状态扰动分别有噪声，它们恰是同一随机量，不应重复计入不确定性。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

$D=2$，未更新的下一步方差为二。$S=1/2$ 时 $B=3/2$，方差 $2-9/8=7/8$；$S=-1/2$ 时 $B=1/2$，方差 $2-1/8=15/8$。若误用独立增益，两个模型都使预测方差增加 $S^2/D=1/8$；实际分别为一与二。真正不同的是新息中与下一状态相关的成分是相加还是抵消。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

$y_0=x_0+v_0$，$y_1=x_0+w_0+v_1$，方差分别为二、三，交叉协方差 $1+1/2=3/2$。整体行列式 $6-9/4=15/4$。递推的首个新息方差二，预测 $x_1$ 的方差 $2-(3/2)^2/2=7/8$；故第二个新息方差 $7/8+1=15/8$，乘积也是 $15/4$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

$\operatorname{Cov}(x,y)=4+1=5$、$\operatorname{Var}(y)=4+1+2=7$，所以均值 $(5/7)y$，方差 $4-25/7=3/7$。若把 $v$ 错当成与已经实现的 $x$ 独立，会用增益 $4/5$ 与方差 $4/5$。本章正常的当前更新之所以不显式见到 $S_t$，条件正在于相关的 $w_t$ 还没有进入当前状态；这道题的时间位置恰好不同。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

$z_{t+1}=2-1=1$，$D=2-1=1$，$V_t=1+1+1=3$，$C_t=2\cdot1\cdot1+1=3$。更新增益为一，故后验均值 $2m_t+1\cdot(1-Dm_t)=1$，方差 $4+1-3^2/3=2$。分式递推也给 $F(1)=(5+1)/(1+2)=2$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

初始观测的方差为五，增益 $4/5$，$m_0=4$，$P_0=4-16/5=4/5$。由于 $A=B=1$，更新每步增加 $QR/(Q+R)=6/5$，故 $P_t=(4+6t)/5$。差分只看到各次新扰动的和，与 $(x_0,v_0)$ 独立；若不保留 $y_0$，会丢掉把初态方差从四降到 $4/5$ 的那一条信息，往后只看差分并不能补回。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

$F(P)=(5P+1)/(P+2)$，方程 $P^2-3P-1=0$ 的正根为 $(3+\sqrt{13})/2$。$F$ 非减，故从不超过该根的 $P$ 出发，$F(P)\le F(P_*)=P_*$。而 $F(P)-P$ 在区间 $[0,P_*)$ 为正，所得递推单调增加但不会越过，再由连续性将极限代回方程即可确认。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

极限是 $[(6/5)^2-1](1+2)=(11/25)\cdot3=33/25$。恰好相等时，$P_{t+1}=(36/25)P_t+2/3$，迭代为 $(36/25)^t P_0+(2/3)[(36/25)^t-1]/(11/25)$。因此没有正的有限稳态，连从零先验方差出发也会因每步不可辨认的扰动而几何增长。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

$P_t=0$ 时差分的新息是 $Hw_t+\eta_t=w_t+\eta_t$，方差五，下一状态就是 $w_t$、与新息的交叉协方差为二。正确增益 $2/5$，实际误差方差 $2-4/5=6/5$。误把两噪声当独立会给交叉协方差零，只预测零，实际误差方差二。是否知道之前的状态，不影响这次观测中仍然含有当前过程扰动这个事实。

</div>


## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$a=0$ 给 $F_h=1$、$B_h=ch=1$、$Q_h=qh=3/2$。再代入例题 24.3 的一般公式，
$$
 R_h=r h+qc^2h^3/3=2+1/2=5/2,\qquad
 C_h=qc h^2/2=3/4.
$$
所以即使基础 Brownian 噪声相互独立，两个离散误差仍有正协方差。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

由 $D_a'(u)=e^{au}$ 和 $D_a(0)=0$，积分 $e^{au}D_a(u)$ 即 $D_a(h)^2/2$，故 $C_h=qcD_a(h)^2/2$。因 $h>0$ 时 $D_a(h)>0$，当 $q>0$ 时协方差的符号恰与 $c$ 相同，而当 $q=0$ 或 $c=0$ 时为零。传感器系数反向会使同一温度扰动与测量误差的相关方向也反向。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

有 $Q_h=1,R_h=4/3,C_h=1/2$，而 $F_h=1,B_h=1,P=0$。因此（24.4）给出
$$
 P^+=1-\frac{(1/2)^2}{4/3}=\frac{13}{16}.
$$
段初状态无不确定性，但段内新增的随机温度扩散仍不确定。积分读数含有它的信息（交叉协方差为 $1/2$），所以能够把段末原本为一的预测方差减小到 $13/16$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

$c=0$ 使 $B_h=C_h=0,R_h=rh$，所以 $K_h=0$。方差更新退回 $P^+=F_h^2P+Q_h$，均值只作预测 $m^+=F_hm$。此时观测 $dY=\sqrt r\,dV$ 是独立于状态的纯仪器随机波动，不能提供关于温度的条件信息。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

由（24.5）$P^+-P=h(0+2-1)+O(h^2)=h+O(h^2)$。如果只在计算方差扣除量时省略 $C_h$， 该项前后的分子差为 $O(h^2)$，原分子是 $O(h)$，平方差是 $O(h^3)$；分母为 $rh+O(h^2)$，故造成的方差差为 $O(h^2)$，不改变本题的一阶式。但任意固定的非零间隔下，$C_h$ 一般不为零，省略后的模型会改变条件方差；同一连续一阶极限不证明有限间隔公式相同。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$\kappa=c^2/r=1$，方差方程为 $P'=1-P^2$。由（25.6），正稳态方差为一，负根为负一，不属于方差允许范围。稳态增益为 $K_*=cP_*/r=1$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$\sqrt{a^2+\kappa q}=\sqrt{1+3}=2$，代数根为 $P_*=(-1+2)=1$、$P_-=(-1-2)=-3$。非负初值的方差微分方程是 $P'=-2P+3-P^2=-(P-1)(P+3)$，因而低于一时上升、高于一时下降。所有非负初值的长期方差极限均为一。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$c=0$ 时恒有 $K=0$。再取 $a=0$，候选均值方程变为 $dm=0$，因此 $m_t=m_0$；方差方程为 $P'=q$，故 $P(t)=P_0+qt$。观测完全是由独立的 $V$ 驱动的随机读数，不含状态项，条件温度分布与未观察该读数时的温度分布相同。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

若比较的两套单步公式具有相同的主项且局部误差差至多 $C h^3$，并保持随状态的 Lipschitz 型单步差控制 $1+Lh$，递推变为 $d_{k+1}\le(1+Lh)d_k+C h^3$。从零误差起逐步展开，$kh\le T$ 时可界为 $CTh^2e^{LT}$，所以全局误差阶为 $O_T(h^2)$。这条结论要求比较双方的单步一致性为二阶；单纯一方局部余项变小而另一方仍为 $O(h^2)$ 时不能推出。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

当 $a=0$ 时，正稳态方差由 $\kappa P_*^2=q$ 给 $P_*=\sqrt{qr}/|c|$。稳态增益为 $cP_*/r=\operatorname{sign}(c)\sqrt{q/r}$。因此仪器噪声方差率 $r$ 乘四，稳态误差方差乘二，而稳态增益只为原来的一半（其符号不变）。信息较弱，条件状态误差增大；同样的累计创新则产生较小的估计调整。

</div>

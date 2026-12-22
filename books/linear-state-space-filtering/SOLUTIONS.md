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

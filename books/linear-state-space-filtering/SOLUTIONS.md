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

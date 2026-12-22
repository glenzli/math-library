# 第二章　高斯条件分布与矩阵 Kalman 滤波

第一章的温度计只读出当前温度，但我们有时还想估计温度每一步改变多少。温度和变化量并不独立：若上一步变化量偏大，这一步温度就可能比预测更高。所以一次比预期偏高的读数，不但会改变温度估计，也可能改变对变化量的估计，即使温度计没有直接测量后者。

矩阵里的非对角项正是用来记这种联系的。与其重新对多元密度配方，我们先把预测误差拆成两块：一块由读数决定，另一块与读数独立。拆完便得到更新公式，再把一次更新重复使用，就能从第一章的标量递推走到多个状态量、多个读数的情形。

## 2.1 用一个高斯投影取出读数里的信息

本章向量均为实列向量，$A^{\mathsf T}$ 表示转置。写 $P\succeq0$ 表示 $P$ 对称且 $z^{\mathsf T}Pz\ge0$ 对所有 $z$ 成立，$P\succ0$ 要求对非零 $z$ 严格为正。写 $P\preceq P'$ 是指 $P'-P\succeq0$。对随机列向量 $X,Y$，用
$$
\operatorname{Cov}(X,Y)=\mathbb E[(X-\mathbb EX)(Y-\mathbb EY)^{\mathsf T}]
$$
表示交叉协方差，$\operatorname{Cov}(X)=\operatorname{Cov}(X,X)$。

允许**退化高斯向量**：若 $Z$ 是各坐标独立的标准正态向量，$X=m+LZ$ 的分布记为 $\mathcal N(m,LL^{\mathsf T})$，不要求 $L$ 满秩。任意半正定 $P$ 都可取平方根写成 $LL^{\mathsf T}$。特征函数
$$
\mathbb E[e^{i u^{\mathsf T}X}]
=\exp\{i u^{\mathsf T}m-\tfrac12u^{\mathsf T}Pu\}
$$
说明分布只由均值 $m$ 和协方差 $P$ 决定。若把两块向量合起来仍为高斯，称它们**联合高斯**。对联合高斯的两块，交叉协方差为零时，上式中没有交叉项，联合特征函数等于两个边际特征函数的乘积。由特征函数的唯一性，两块向量独立。这一点对退化分布同样成立，但对非联合高斯向量一般不成立。

**定理 2.1（高斯条件分布）。** 令 $(X,Y)$ 联合高斯、均值为 $(\mu,\nu)$，协方差分块为
$$
\operatorname{Cov}\begin{pmatrix}X\\Y\end{pmatrix}=
\begin{pmatrix}P&C\\ C^{\mathsf T}&S\end{pmatrix},
\qquad S\succ0.
$$
设 $K=CS^{-1}$。给定 $Y=y$ 时，$X$ 的条件分布为
$$
\mathcal N\bigl(\mu+K(y-\nu),\ P-CS^{-1}C^{\mathsf T}\bigr).
\tag{2.1}
$$
不需要 $P$ 可逆。

**证明。** 令 $E=X-\mu-K(Y-\nu)$，则 $(E,Y)$ 联合高斯，且
$$
\operatorname{Cov}(E,Y)=C-KS=0,\qquad
\operatorname{Cov}(E)=P-CS^{-1}C^{\mathsf T}.
$$
第二式由展开 $\operatorname{Cov}(X-KY)$ 并用 $KS=C$ 得出。由联合高斯性，$E$ 独立于 $Y$，且中心为零。在等式 $X=\mu+K(Y-\nu)+E$ 中，给定 $Y=y$ 只固定第一部分的位置，不改变 $E$ 的分布，因此得到式 (2.1)。这给出条件分布的一个可测版本；由于 $S\succ0$，观测 $Y$ 有处处为正的密度，这一高斯公式可在每个 $y$ 处使用。式 (2.1) 的协方差一定半正定，因为它是 $E$ 的协方差。

条件均值 $m(y)$ 不只是在所有线性修正里最优。令 $b(Y)$ 是任何平方可积的估计，对固定的 $Y$ 有
$$
\mathbb E[\|X-b(Y)\|^2\mid Y]
=\operatorname{tr}(\operatorname{Cov}(X\mid Y))+\|m(Y)-b(Y)\|^2,
$$
其中交叉项因 $X-m(Y)$ 的条件均值为零而消失。因此条件均值在全部这样的估计中使平方误差最小，且其他估计若达到同一误差，必须几乎处处与它相同。

## 2.2 一次线性观测如何改均值与协方差

**命题 2.2（一次观测的更新）。** 令 $X\sim\mathcal N(\bar m,\bar P)$、$V\sim\mathcal N(0,R)$ 独立，$\bar P\succeq0$、$R\succ0$，并观测 $Y=HX+V$。定义
$$
S=H\bar P H^{\mathsf T}+R,\qquad K=\bar P H^{\mathsf T}S^{-1}.
$$
给定 $Y=y$ 后，$X$ 的均值和协方差分别为
$$
m=\bar m+K(y-H\bar m),\qquad
P=\bar P-\bar P H^{\mathsf T}S^{-1}H\bar P.
\tag{2.2}
$$
协方差另可写成两个半正定项之和（Joseph 形式）：
$$
P=(I-KH)\bar P(I-KH)^{\mathsf T}+KRK^{\mathsf T}
\preceq\bar P.
\tag{2.3}
$$

**证明。** 读数的均值是 $H\bar m$，协方差是 $S$，与状态的交叉协方差为 $\bar P H^{\mathsf T}$。独立噪声的协方差 $R\succ0$ 保证 $S\succ0$，所以定理 2.1 可用。也可以把条件残差写成 $(I-KH)(X-\bar m)-KV$。由 $X,V$ 独立，两个项的交叉协方差为零，得到式 (2.3) 的等式。最后，$\bar P-P=KSK^{\mathsf T}\succeq0$，故 $P\preceq\bar P$。

这个不等式比较的是**同一个状态向量在这次读数前后**的不确定性，并不比较相邻时刻的滤波协方差。如果只关心方向 $z$ 上的量 $z^{\mathsf T}X$，方差减少了
$$
z^{\mathsf T}(\bar P-P)z=(H\bar P z)^{\mathsf T}S^{-1}(H\bar P z).
$$
所以没有被 $H$ 直接读出的分量，也可能变得更确定；真正决定是否有改进的是 $H\bar P z$ 是否为零。有些方向甚至可以随读数**反向**更新，例如状态的两个分量负相关时。$K$ 是矩阵，不是每个分量都落在 $0$ 与 $1$ 之间的“平均权重”。

## 2.3 把一次投影重复做：Kalman 递推

**定理 2.3（离散线性高斯滤波）。** 设 $X_0\sim\mathcal N(m_0,P_0)$。对 $t=1,\ldots,T$，
$$
X_t=F_tX_{t-1}+W_t,\qquad Y_t=H_tX_t+V_t,
$$
其中 $F_t,H_t$ 是给定的实矩阵，状态维数固定，观测维数可以随 $t$ 改变。$X_0$ 和全部 $W_t\sim\mathcal N(0,Q_t)$、$V_t\sim\mathcal N(0,R_t)$ 相互独立，$P_0,Q_t\succeq0$、$R_t\succ0$。仍用 $\bar m_t,\bar P_t$ 表示给定 $Y_{1:t-1}$ 后的预测均值、协方差，用 $m_t,P_t$ 表示给定 $Y_{1:t}$ 后的滤波均值、协方差。则两种条件分布皆为高斯，且
$$
\begin{aligned}
\bar m_t&=F_tm_{t-1},              &\bar P_t&=F_tP_{t-1}F_t^{\mathsf T}+Q_t,\\
\nu_t&=Y_t-H_t\bar m_t,            &S_t&=H_t\bar P_t H_t^{\mathsf T}+R_t,\\
K_t&=\bar P_t H_t^{\mathsf T}S_t^{-1},\\
m_t&=\bar m_t+K_t\nu_t,            &P_t&=\bar P_t-K_tS_tK_t^{\mathsf T}.
\end{aligned}
\tag{2.4}
$$
这里 $Y_{1:0}$ 表示没有读数。残差 $\nu_t$ 称为**新息**：不同时间的新息相互独立，且 $\nu_t\sim\mathcal N(0,S_t)$。所有协方差和增益均由模型参数决定，不随具体读数改变。

**证明。** 固定之前的读数。由于 $(X_{t-1},Y_{1:t-1})$ 只用到较早随机量，独立的 $W_t,V_t$ 在给定旧读数后仍与旧状态独立，且保持原分布。由归纳假设，旧状态条件分布为高斯；加独立高斯过程噪声并作线性变换，得到式 (2.4) 的预测两项。随后应用命题 2.2，写下新息、增益与更新两项。初始分布由题设给定，故归纳适用于每步。公式也表明预测、滤波的协方差和增益都是确定的矩阵。

给定 $Y_{1:t-1}$，新息 $\nu_t$ 的条件分布为 $\mathcal N(0,S_t)$，与旧读数无关。所以对任意 Borel 集 $A$ 及任意旧读数事件 $B$，$\mathbb P(\{\nu_t\in A\}\cap B)=\mathbb P(\nu_t\in A)\mathbb P(B)$，即 $\nu_t$ 独立于旧读数。更早的新息是旧读数的函数（由式 (2.4) 逐步算出），故按时间归纳得到联合独立。

这一步所需的是给定 $Y_{1:t-1}$ 后的联合分布，不是把过程噪声与所有已滤波的状态都当成独立。噪声一旦进入状态方程，就会与后面的状态相关。

## 2.4 手算：只读温度，却同时修正变化量

**例题 2.4。** 用两个量表示一杯水的状态：相对固定基准的温差 $U$ 和一步温差变化量 $D$。只考虑一步，取 $X_0=(U_0,D_0)^{\mathsf T}\sim\mathcal N(0,I_2)$，令 $F=\begin{pmatrix}1&1\\0&1\end{pmatrix}$、$Q=0$；观测 $H=(1,0)$、$R=1$。实际读到 $y=3$，求状态的预测与更新。

**解。** 预测均值为零，协方差为
$$
\bar P=FF^{\mathsf T}=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
$$
所以 $S=3$、$K=(2/3,1/3)^{\mathsf T}$。由式 (2.2)，
$$
m=\begin{pmatrix}2\\1\end{pmatrix},\qquad
P=\begin{pmatrix}2&1\\1&1\end{pmatrix}
-\frac13\begin{pmatrix}4&2\\2&1\end{pmatrix}
=\begin{pmatrix}2/3&1/3\\1/3&2/3\end{pmatrix}.
$$
变化量没有被直接测量，但预测时它与温差的协方差为 $1$，所以估计由 $0$ 调到 $1$，方差由 $1$ 降到 $2/3$。若预测时把非对角项擅自清零，这两项变化都会被漏掉。

本章只在给定的有限维线性高斯模型内给出精确递推，不从数据估计 $Q_t,R_t$，也不在非高斯模型中把不相关当成独立。标准矩阵递推可对照 [Särkkä 与 Svensson，*Bayesian Filtering and Smoothing* 第二版，§6.3](https://users.aalto.fi/~ssarkka/pub/bfs_book_2023_online.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（退化状态）。** 令 $U,V$ 独立且都服从 $\mathcal N(0,1)$，状态 $X=(U,2U)^{\mathsf T}$，读数 $Y=X_1+X_2+V$。求 $Y=3$ 后的条件均值和协方差。第二个分量是否依然恰好是第一个分量的两倍？

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（反向更新）。** 令 $\bar m=0$、$\bar P=\begin{pmatrix}2&-1\\-1&2\end{pmatrix}$、$H=(1,0)$、$R=2$。若读数为 $2$，算出 $K,m,P$。为什么第二个分量的均值下降，尽管观测只读了第一个分量？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（各自高斯还不够）。** 令 $U\sim\mathcal N(0,1)$，$\varepsilon$ 是与 $U$ 独立的等概率符号 $\pm1$。取 $X=U$、$Y=\varepsilon U$。证明 $X,Y$ 各自为标准高斯、交叉协方差为零，但不独立；求 $\mathbb E[X\mid Y]$ 与 $\operatorname{Var}(X\mid Y)$，并指出定理 2.1 的哪一条假设失败。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（一起读还是分开读）。** $U\sim\mathcal N(m,1)$，$Y_1=U+V_1$、$Y_2=U+V_2$，其中 $V_1\sim\mathcal N(0,1)$、$V_2\sim\mathcal N(0,2)$，它们与 $U$ 相互独立。用一次二维观测更新条件均值和方差，再把两条读数按任一次序依次更新，核对结果相同。两次观测之间没有状态过程噪声。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（直接核对新息）。** 沿用第一章的标量模型，设 $m_0=0$、$P_0=q=r=1$。写出 $\nu_1,\nu_2$，不调用定理 2.3 的独立性结论，直接从 $(Y_1,Y_2)$ 的协方差检验两次新息的方差和独立性。

</div>

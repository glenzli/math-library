# 第十九章　把三对角矩阵切成两半，再把全部振型接回来

一条三对角链只在相邻位置耦合。在某个接缝把它切开，左右两半可以分别求谱，可若只是删掉接缝的两个对称非零元，补回去的矩阵通常是秩二。关键是同时改一改接缝两边的对角值，这样要补回的恰好是一条秩一耦合。这里不只要找到新特征值，还要确认交付的全部特征向量不是对着同一条方向重复计数。

## 19.1　补一条连接，只需要一次秩一更新

**命题 19.1（三对角的分治拆分）。** 令 $T$ 是 $n$ 阶实对称三对角矩阵，在 $k$ 与 $k+1$ 之间切分（$1\le k<n$）。设接缝值 $\beta=T_{k,k+1}$ 非零，$\rho=|\beta|$、$s=\operatorname{sgn}(\beta)$。把左块的末对角元、右块的首对角元各减 $\rho$，得 $T_L,T_R$。于是
$$
T=\operatorname{diag}(T_L,T_R)+\rho vv^\mathsf T,\qquad
v=e_k+s e_{k+1}.
\tag{19.1}
$$
若 $Q_jD_jQ_j^\mathsf T=T_j$ 是左右块的正交特征分解，记 $Q=\operatorname{diag}(Q_L,Q_R)$、$D=\operatorname{diag}(D_L,D_R)$，则
$$
Q^\mathsf T TQ=D+\rho zz^\mathsf T,\qquad z=Q^\mathsf T v .
\tag{19.2}
$$

**证明。** $\rho vv^\mathsf T$ 恰在两处对角元各加 $\rho$，两处接缝各加 $s\rho=\beta$，别处不变。正交共轭给出 (19.2)。左半的 $z$ 是 $Q_L$ 的末行转置，右半是 $s$ 乘 $Q_R$ 的首行转置，因此只要获得端点模态分量即可建立世俗方程。解出缩减秩一矩阵的整个正交特征基后，乘回 $Q$ 并恢复消去方向，得到原矩阵的特征基。

若 $\beta=0$，两半本就不耦合，直接合并各自特征值和嵌入的特征向量即可；不能在这种情形计算 $\operatorname{sgn}(\beta)$ 后再按非零极点求根。递归以一阶块为底，在每个接缝依[第十八章](18_secular_equations_and_rank_one_eigenvalue_updates.md)重排、合并重极点和求根。取平衡切分时，彼此独立的两半可分别完成；但合并阶段若需要整套向量，还要把每个向量映回原坐标，不能用「只求根」的操作数算总开销。

**算例。** 取
$$
T=\begin{pmatrix}1&-1&0\\-1&2&-1\\0&-1&1\end{pmatrix}.
$$
在 $k=1$ 切，左块为 $(0)$，右块为 $\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$，旧频谱是 $0,0,2$。右块零模为 $(1,1)^\mathsf T/\sqrt2$，另一个模为 $(1,-1)^\mathsf T/\sqrt2$；接缝向量是 $e_1-e_2$，故 $z=(1,-1/\sqrt2,-1/\sqrt2)^\mathsf T$。合并两个零极点后，旧零空间里留一个真正的零特征值；活跃权重平方为 $3/2,1/2$，其余两个根满足
$$
\lambda(\lambda-2)\left(1-\frac{3}{2\lambda}+
\frac{1}{2(2-\lambda)}\right)=(\lambda-1)(\lambda-3)=0 .
$$
得到完整特征值 $0,1,3$。留存的零模是全一向量，说明合并不是把两个旧零极点当作两个独立的奇点。

## 19.2　小分量可忽略，但它不是精确的零

**命题 19.2（近似消去的绝对谱代价）。** 写 $z=z'+e$，若在合并中用 $z'$ 代替 $z$，则对按升序排列、含重数的特征值，逐个有
$$
|\lambda_i(D+\rho zz^\mathsf T)-\lambda_i(D+\rho z'z'^\mathsf T)|
\le \rho\|e\|_2(\|z\|_2+\|z'\|_2).
\tag{19.3}
$$
把某些小的 $z$ 分量置零是该命题的一种应用；把两个不等的对角极点硬合在一起，还需要另计对角扰动。

**证明。** 差矩阵写作 $\rho(ez^\mathsf T+z'e^\mathsf T)$。秩一矩阵 $xy^\mathsf T$ 的谱范数为 $\|x\|_2\|y\|_2$（取 $y/\|y\|_2$ 验证可取等；$y=0$ 时显然），所以右端是差的谱范数上界。对称矩阵 $M,N$ 若 $\|M-N\|_2\le h$，则两者的单位向量 Rayleigh 商至多差 $h$。按同一维数子空间应用最大最小原理，得每个同编号特征值至多差 $h$。把该事实用于上述差，得到 (19.3)。

这个界控制绝对谱值，不声称某个特征向量方向保持。如果两根非常近，幅度很小的扰动也可能换掉配对或大幅旋转方向；此时[第十五章](15_residual_gap_subspace_certificates_and_perturbation.md)的分离条件会决定可交付的是单个方向还是整块子空间。

## 19.3　成套验收：残差与近似正交都必须检查

**定理 19.3（整谱的后验配对证书）。** 给定实对称 $T$、方阵 $\widehat Q$ 和实对角 $\widehat\Lambda$；记 $R=T\widehat Q-\widehat Q\widehat\Lambda$。若
$$
\|I-\widehat Q^\mathsf T\widehat Q\|_2\le d<1,\qquad
h=\frac{d}{1+\sqrt{1-d}},
$$
则按升序排列的特征值有
$$
|\lambda_i(T)-\lambda_i(\widehat\Lambda)|
\le \|R\|_2+
 \bigl(\|T-cI\|_2+\|\widehat\Lambda-cI\|_2\bigr)h
\quad(1\le i\le n)
\tag{19.4}
$$
对任意实数 $c$ 都成立。实际验收可用向上界定的谱范数或更易求的 Frobenius 上界；证书要求这些是**实际**残差与正交误差的上界。

**证明。** $\widehat Q^\mathsf T\widehat Q$ 的谱落在 $[1-d,1+d]$，所以 $\widehat Q$ 可逆。由奇异值分解 $\widehat Q=W\Sigma V^\mathsf T$ 取正交 $U=WV^\mathsf T$。奇异值 $\sigma$ 满足
$$
|\sigma-1|=\frac{|\sigma^2-1|}{1+\sigma}\le h,
\qquad \|\widehat Q-U\|_2\le h .
$$
在残差中同时将 $T,\widehat\Lambda$ 减去 $cI$ 不改变 $R$；对 $U$ 的残差亦如此。因此
$$
\begin{aligned}
TU-U\widehat\Lambda
&=R+(T-cI)(U-\widehat Q)-(U-\widehat Q)(\widehat\Lambda-cI),\\
\|T-U\widehat\Lambda U^\mathsf T\|_2&=\|TU-U\widehat\Lambda\|_2 .
\end{aligned}
$$
取上界，再用命题 19.2 证明中的同编号谱比较即得 (19.4)。

只检视每列的残差可能把同一个准确特征向量重复交付。这里先用一次正交误差验收排除此问题，再用残差给出整套特征值的可配对误差。若某根必须达到很高的相对精度，(19.4) 的绝对界可能没有足够分辨率，应回到有精确局部括区或其它可验证相对误差的步骤，而不是多打印几位。

## 习题

<div data-mb-exercise="ch19-ex01">

**习题 19.1。** 对 $T=\begin{pmatrix}2&2&0\\2&5&1\\0&1&5\end{pmatrix}$ 在 $k=1$ 拆分。求旧极点并证明它们都活跃，用交错写出三个新根区间；不用求根，核对新旧迹的变化。

</div>

<div data-mb-exercise="ch19-ex02">

**习题 19.2。** 把正文的三阶链改在 $k=2$ 切，再求活跃的两个权重平方，核对谱。用原矩阵乘法给出三个互相正交的特征方向。

</div>

<div data-mb-exercise="ch19-ex03">

**习题 19.3。** 设 $\rho=2$、$z=(3,1/25)^\mathsf T$。将第二分量置零，证明不论 $D$ 是什么实二阶对角阵，配对谱值的移动都小于 $1/2$。举一个对称二阶矩阵例子，说明仅有一个很小的谱扰动上界不足以判断某一个特征方向。

</div>

<div data-mb-exercise="ch19-ex04">

**习题 19.4。** 取 $T=\operatorname{diag}(1,4)$、$\widehat Q=\operatorname{diag}(1,101/100)$、$\widehat\Lambda=\operatorname{diag}(1,201/50)$。分别用 $c=0$、$c=5/2$ 计算 (19.4) 的保证值，比较二者；两列实际配对误差各是多少？

</div>

<div data-mb-exercise="ch19-ex05">

**习题 19.5。** 取 $T=\operatorname{diag}(0,4)$。给出两列均已归一化、残差为零却把一个特征值漏掉的一份错误交付。实际算出正交误差范数；再修改一列和相应标值使 (19.4) 认证这份修正。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)

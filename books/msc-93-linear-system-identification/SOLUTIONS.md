# 习题解答

## 第一章

<div data-mb-solution="lsi-01-ex01-answer" data-mb-for="lsi-01-ex01">

**解答 1.1。** 两张数据表为 $Z=\begin{pmatrix}0&2\\1&-1\end{pmatrix}$、$X_+=(2,5)$。$Z$ 的行列式为 $-2$，故满秩且只有一个解。第一列给 $B=2$，第二列给 $2A-B=5$，所以 $A=7/2$、$B=2$。

</div>

<div data-mb-solution="lsi-01-ex02-answer" data-mb-for="lsi-01-ex02">

**解答 1.2。** 每一步只要求 $A+B=1$，故 $(A,B)=(a,1-a)$ 对任意实数 $a$ 都相符。新初态和输入给下一状态 $A\cdot0+B\cdot1=1-a$，随 $a$ 改变。例如 $(1,0)$ 给出零，$(0,1)$ 给出一。重复原来的样本只会增加相同的列，无法检验这个新方向。

</div>

<div data-mb-solution="lsi-01-ex03-answer" data-mb-for="lsi-01-ex03">

**解答 1.3。** $Z=\begin{pmatrix}1&1\\0&0\end{pmatrix}$，$X_+=(1,2)$。取 $v=(1,-1)^{\mathsf T}$，有 $Zv=0$，而 $X_+v=-1\ne0$，核包含条件失败。两步用同一状态和输入却记录了不同的下一状态，因而没有所求的固定线性更新规则。

</div>

<div data-mb-solution="lsi-01-ex04-answer" data-mb-for="lsi-01-ex04">

**解答 1.4。** $Z=(1,2)$，$X_+=(2,5)$，故 $\widehat A=(1\cdot2+2\cdot5)/(1^2+2^2)=12/5$，比真值 $2$ 大 $2/5$。相对于实际回归列，残差为 $E=(0,1)$，其范数为 $1$，而 $Z$ 的单个行奇异值为 $\sqrt5$。误差上界是 $1/\sqrt5$，实际误差 $2/5$ 落在该界内。

</div>

<div data-mb-solution="lsi-01-ex05-answer" data-mb-for="lsi-01-ex05">

**解答 1.5。** 因 $y_k=1+\eta_k$，残差为 $\eta_{k+1}-\eta_k$。展开乘积取期望，独立性与零均值消去一次项和异时刻的乘积，留下 $-\mathbb E\eta_k^2=-c^2$。又有 $\mathbb E[y_k^2]=1+c^2$，$\mathbb E[y_{k+1}y_k]=1$。把总体损失作为斜率的二次函数求极小，得到 $1/(1+c^2)$。$c>0$ 时它小于真系数 $1$。

</div>

## 第二章

<div data-mb-solution="lsi-02-ex01-answer" data-mb-for="lsi-02-ex01">

**解答 2.1。** $H_0=(2)$、$H_1=(-6)$。给定分解的左、右逆分别是 $P_L=1/2$、$Q_R=1$，所以 $A=-3$、$B=1$、$C=2$、$D=-1$。第三个非零时序的读数为 $G_3=CA^2B=2\cdot9=18$。

</div>

<div data-mb-solution="lsi-02-ex02-answer" data-mb-for="lsi-02-ex02">

**解答 2.2。** 取 $P_L=I_2,Q_R=H_0^{-1}$ 得

$$
A=H_1H_0^{-1}=\begin{pmatrix}0&1\\-2&3\end{pmatrix},
\quad B=(2,3)^{\mathsf T},\quad C=(1,0),\quad D=1.
$$

若正文实现的状态为 $x$，以 $z=H_0x$ 定义新坐标。正文的转移矩阵为 $H_0^{-1}H_1$，故新矩阵为 $H_0(H_0^{-1}H_1)H_0^{-1}=H_1H_0^{-1}$。原输入列为 $e_1$，乘 $H_0$ 得新输入列。原输出行是 $H_0$ 的第一行，右乘 $H_0^{-1}$ 变成 $(1,0)$，直接传递项原样保留。

</div>

<div data-mb-solution="lsi-02-ex03-answer" data-mb-for="lsi-02-ex03">

**解答 2.3。** $B,AB,A^2B$ 依次为 $e_1,e_2,e_3$，而 $C,CA,CA^2$ 依次为 $e_3^{\mathsf T},e_2^{\mathsf T},e_1^{\mathsf T}$，所以可达可观。除 $G_3=1$ 外其余参数都为零。首表依次为

$$
H_0(2,2)=\begin{pmatrix}0&0\\0&1\end{pmatrix},
\qquad
H_0(3,3)=\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix}.
$$

它们的秩分别为一和三。较短的表只有一个非零列。后一张表的三列是倒排的标准基，取得真实维数。

</div>

<div data-mb-solution="lsi-02-ex04-answer" data-mb-for="lsi-02-ex04">

**解答 2.4。** 对两个 $\lambda$ 都有 $G_0=0$、$G_k=(1/2)^{k-1}$（$k\ge1$），因为 $C$ 只取第一坐标。$H_0(2,2)=\begin{pmatrix}1&1/2\\1/2&1/4\end{pmatrix}$ 的第二列是第一列的一半，秩为一。标量系统 $A=1/2,B=C=1,D=0$ 产生这组全部读数。任何实现的维数至少是首表的秩，因此这个一维实现已经最小，两个隐藏特征值都不能由读数确定。

</div>

<div data-mb-solution="lsi-02-ex05-answer" data-mb-for="lsi-02-ex05">

**解答 2.5。** 这里 $r=2,s=1$，一个输入列块包含 $m=2$ 个真实列。数据给

$$
H_0=\begin{pmatrix}1&1\\1&2\end{pmatrix},
\qquad H_1=\begin{pmatrix}1&2\\1&4\end{pmatrix}.
$$

行列式 $\det H_0=1$，故秩为二并符合定理。取 $P=H_0,Q=I_2$，得到 $A=H_0^{-1}H_1=\operatorname{diag}(1,2)$。$Q$ 的首个输入块是它全部两列，故 $B=I_2$。$P$ 的第一行是 $C=(1,1)$，直接传递为 $D=(0,1)$。若只取 $Q$ 的第一列，就会少恢复一个实际输入通道。

</div>

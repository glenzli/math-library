# 第二十四章　三角矩阵代数：怎样把两边的模粘在一起

上一章把半单商作为子代数放回原处，但它和根基之间仍有交叉乘积。三角矩阵代数把一种这样的交叉乘积单独留下：两个对角代数各管一类模，右上角的双模规定怎样从一边作用到另一边。这种粘合会改变投射性，甚至把投射分解多拖长一步。要找到那一步，不必先分类全部不可分解表示，只需写出模本身的三个数据。

## 24.1 模的一份完整说明

取有限维含幺 $k$-代数 $B,C$ 与有限维 $B$-$C$ 双模 $M$，记

$$
T=\begin{pmatrix}B&M\\0&C\end{pmatrix}.
$$

乘法用两个代数的乘法和 $M$ 的两个作用，右上角满足 $(tt')_{12}=b m'+m c'$，其中 $t$ 的块为 $b,m,c$，$t'$ 的块为 $b',m',c'$。以下模均为有限维左模。

**命题 24.1（模、态射和正合性）。** 一个 $T$-模等价于数据 $(X,Y,\theta)$，其中 $X$ 是 $B$-模，$Y$ 是 $C$-模，$\theta:M\otimes_C Y\to X$ 是 $B$-线性映射。两个这样的数据之间的态射是 $(\alpha,\beta)$，满足

$$
\alpha\theta=\theta'(1_M\otimes\beta).
$$

一条模序列正合当且仅当其 $X$ 序列与 $Y$ 序列分别正合。

**证明。** 对角幂等元 $e_B,e_C$ 正交且和为单位，故任给左模 $N$，底层向量空间分成 $X=e_BN$ 与 $Y=e_CN$。相应的对角块给出两种模结构，右上角作用只从 $Y$ 到 $X$。结合律要求 $(mc)y=m(cy)$，因此这个作用经张量积下降成 $\theta$，又由 $(bm)y=b(my)$ 保证 $B$-线性。反过来，在 $X\oplus Y$ 上令

$$
\begin{pmatrix}b&m\\0&c\end{pmatrix}\cdot(x,y)
=\bigl(bx+\theta(m\otimes y),\,cy\bigr).
$$

连续作用两次，与一次作用乘积相比，右上角两项分别由 $B$-线性和 $C$-平衡吻合；单位显然作用为恒等。两种构造在模上互逆。模同态必须与对角投影交换，因此由 $\alpha,\beta$ 组成；与右上角作用交换就是上面的式子。作为向量空间映射，它按两块直和，故核与像逐块计算，正合性判准也成立。

下面区分三种模：

$$
U(X)=(X,0,0),\qquad
V(Y)=(M\otimes_C Y,Y,\operatorname{id}),\qquad
W(Y)=(0,Y,0).
$$

$V(Y)$ 与 $W(Y)$ 都有第二分量 $Y$，但投射性可能完全不同。$V$ 带上了由 $M$ 送出的整个第一分量，而 $W$ 把这一分量直接定为零。

## 24.2 投射性的精确判据

**定理 24.2（投射三元组）。** $N=(X,Y,\theta)$ 投射，当且仅当 $Y$ 是投射 $C$-模、$\theta$ 是单射，且 $\operatorname{coker}\theta$ 是投射 $B$-模。

**证明。** 正则左模 $T=Te_B\oplus Te_C$ 在三元组表示下恰为 $U(B)\oplus V(C)$。所以对投射的 $P$ 与 $Q$，$U(P)$ 和 $V(Q)$ 分别是有限个 $Te_B$ 与 $Te_C$ 的直和因子，因而投射。任意有限自由 $T$-模满足三条条件。它的一个直和因子仍满足：$Y$ 与余核都按直和分开，$\theta_1\oplus\theta_2$ 单射时每一分量都单射。有限维投射模是有限自由模的直和因子，故条件必要。

反过来，若三条件成立，$0\to M\otimes_CY\xrightarrow{\theta}X\to\operatorname{coker}\theta\to0$ 作为 $B$-模列因末项投射而分裂。把分裂给出的 $X$ 直和代进三元组，就得到 $N\cong U(\operatorname{coker}\theta)\oplus V(Y)$，因而投射。证明不要求 $M$ 在任一边平坦。

特别地，即使 $Y$ 投射，$W(Y)$ 也只有在 $M\otimes_CY=0$ 时才投射。真正失败的是那条零映射的单射性，不是 $Y$ 的投射性。

## 24.3 被压掉的分量怎样贡献一个投射次数

用 $\operatorname{pd}_T$ 表示投射维数，用 $d_T$ 表示所有有限维左 $T$-模的投射维数上确界；对 $B,C$ 同样定义。以下维数允许 $\infty$。首先，$U$ 正合且送投射模到投射模，且

$$
\operatorname{Ext}_T^r(U(X),U(X'))\cong
\operatorname{Ext}_B^r(X,X')\qquad(r\ge0).
$$

这是把 $X$ 的 $B$-投射分解逐项送入 $U$，利用命题 24.1 的 Hom 描述所得。因而 $\operatorname{pd}_T U(X)=\operatorname{pd}_B X$：给定 $r$，若一个模的第 $r$ 层核不投射，从投射模到它的一个满射就给出非劈裂扩张，由维数移位可检测到非零的 $(r+1)$ 次 Ext。另一方面，逐个取 $Y$ 分量的函子正合，且定理 24.2 表明它保存投射性，所以 $\operatorname{pd}_C Y\le\operatorname{pd}_T(X,Y,\theta)$。

**定理 24.3（对角上界与一阶跳跃）。** 若 $M$ 作为右 $C$-模平坦，则

$$
\max(d_B,d_C)\le d_T\le\max(d_B+1,d_C).
$$

若 $C$ 半单且 $M\ne0$，则还有精确公式

$$
d_T=\max\bigl(d_B,\ 1+\operatorname{pd}_B M\bigr).
$$

若 $M=0$，$T=B\times C$，维数是 $\max(d_B,d_C)$。

**证明。** 下界由 $U(X)$ 及 $W(Y)$ 和刚才的投射维数比较得到，不需平坦。若 $M_C$ 平坦，则 $V$ 正合且送投射模到投射模，送入 $C$-投射分解可见 $\operatorname{pd}_T V(Y)\le\operatorname{pd}_C Y$。对任意 $N=(X,Y,\theta)$ 有正合列

$$
0\longrightarrow U(M\otimes_CY)\longrightarrow
U(X)\oplus V(Y)\longrightarrow N\longrightarrow0.
$$

两块上的映射分别是 $u\mapsto(-\theta(u),u)$，及 $((x,u),y)\mapsto(x+\theta(u),y)$，其中 $u\in M\otimes_CY$。核、像与粘合映射均可逐块核对。对短正合列 $0\to K\to P\to N\to0$，Ext 长正合列给 $\operatorname{pd}N\le\max(\operatorname{pd}P,1+\operatorname{pd}K)$。把这条界应用在上式，得到 $\max(d_B+1,d_C)$ 的上界。

若 $C$ 半单，每个 $Y$ 都投射，且是某个 $C^r$ 的直和因子。$M\otimes_CY$ 因此是某个 $M^r$ 的 $B$-模因子，投射维数不超过 $\operatorname{pd}_B M$。将此代回同一正合列得第二式的上界。取 $Y=C$ 有

$$
0\longrightarrow U(M)\longrightarrow V(C)\longrightarrow W(C)\longrightarrow0,
$$

中项投射。若 $\operatorname{pd}_B M>0$，包括无穷的情形，由维数移位、上面的 Ext 比较与检测，$\operatorname{pd}_T W(C)=1+\operatorname{pd}_B M$。若 $\operatorname{pd}_B M=0$，这条序列给上界一，$W(C)$ 因零粘合映射的定义域 $M\ne0$ 不是投射而恰取一。于是上界能取到。最后，$M=0$ 时所有模逐块分裂、投射分解也分别计算，得直积的公式。

一个确实跳一阶的例子：取 $B$ 为两个顶点、两条从顶点二指向顶点一的箭图的道路代数。设 $S_i$、$P_i$ 分别为该顶点的简单模和投射模。$P_1=S_1$；$P_2$ 的根基由两条箭张成，是 $P_1^2$，故 $0\to P_1^2\to P_2\to S_2\to0$ 非劈裂。每个有限维模有简单组成列，由 Ext 长正合列归纳知 $d_B=1$。现在取 $C=k$、$M=S_2$，则 $d_T=2$。具体到 $W(k)$，被压掉的 $U(S_2)$ 自己还需要一层投射分解；故与两个对角代数各自拥有的分解相比，这一步不能省略。

进一步阅读：[Mao，Homological aspects of formal triangular matrix rings](https://doi.org/10.15672/hujms.1014028)，文中采用下三角的块记法。这里固定上三角代数，只证明上述可由有限维模三元组直接得到的结论。

## 习题

[本章习题解答](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 取 $B=C=M=k$。给实际的 $T$-模 $N=(k^3,k^2,\theta)$，其中 $\theta(y_1,y_2)=(y_1,y_2,0)$。证明它投射并分解成 $Te_B,Te_C$ 的直和。若换成 $\theta(y_1,y_2)=(y_1,0,0)$，怎样用大小相同的两块得到非投射模？

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 令 $Q$ 为投射 $C$-模。用正合列 $0\to U(M\otimes_CQ)\to V(Q)\to W(Q)\to0$，求任意 $B$-模 $X$ 所对应的 $\operatorname{Ext}^1_T(W(Q),U(X))$，并给出所有更高次的公式。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 对任意 $B$-模 $X$ 和 $C$-模 $Y$，证明 $\operatorname{Ext}^r_T(U(X),W(Y))=0$ 对所有 $r\ge0$ 成立。对照 $B=C=M=k$、$X=Y=k$，交换两边以后是否仍然成立？

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 令 $B=C=k[\varepsilon]/(\varepsilon^2)$、$M=B$ 是通常的正则双模。记 $K=B/(\varepsilon)$。证明 $\operatorname{pd}_T U(K)=\infty$。再分别求 $\operatorname{pd}_T V(C)$ 与 $\operatorname{pd}_T W(C)$。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 令 $B$ 为本章最后的两箭代数，$C=k\times k$，把 $M=S_2\oplus S_1$ 的右 $C$-作用分别放在第一个、第二个坐标上。记 $Q_1,Q_2$ 为 $C$ 的两个一维坐标模。求 $\operatorname{pd}_T W(Q_i)$，并求 $\dim_k\operatorname{Ext}^2_T(W(Q_i),U(S_1))$。

</div>

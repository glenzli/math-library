# 第十二章　纤维化的同调计算

Hopf 纤维化的底空间是球面，纤维是圆。把两者的同调群按次数张量，次数一和次数二各出现一个整数群，而总空间 $S^3$ 的这两个同调群都为零。谱序列把来自底空间骨架的贡献按层记录，再用后续微分说明这些候选类如何消去。对 Hopf 纤维化，这两个整数群之间恰有一支可能非零的微分。

## 12.1 从过滤得到精确偶

取一个有限过滤 $\varnothing=X_{-1}\subseteq X_0\subseteq\cdots\subseteq X_N=X$。当 $p\ge N$ 时记 $X_p=X$，当 $p<0$ 时记 $X_p=\varnothing$。对整数系数定义

$$
D^1_{p,q}=H_{p+q}(X_p),\qquad
E^1_{p,q}=H_{p+q}(X_p,X_{p-1}).
$$

各空间对的长正合列给出三类映射。包含诱导 $i:D^1_{p,q}\to D^1_{p+1,q-1}$，绝对到相对的映射是 $j:D^1_{p,q}\to E^1_{p,q}$，连接同态为 $k:E^1_{p,q}\to D^1_{p-1,q}$。适当移动双次数后，三箭头成一个循环正合图，称为**精确偶**。令 $d_1=jk$，由于 $kj=0$，$d_1^2=0$。

**命题 12.1（派生与有限过滤的收敛）**　从精确偶迭代得到谱序列

$$
d_r:E^r_{p,q}\to E^r_{p-r,q+r-1},\qquad E^{r+1}=H(E^r,d_r).
$$

对 $F_p H_n(X)=\operatorname{im}\big(H_n(X_p)\to H_n(X)\big)$，稳定项满足

$$
E^\infty_{p,q}\cong F_p H_{p+q}(X)/F_{p-1}H_{p+q}(X).
$$

**证明**　对一轮精确偶 $(D,E,i,j,k)$，置 $D'=i(D)$、$E'=H(E,jk)$。定义 $i'$ 为 $i$ 的限制，$j'(i a)=[j(a)]$，$k'([e])=k(e)$。若 $i a=i a'$，则 $a-a'=k(f)$，所以 $j(a)-j(a')=jk(f)$ 给同一个类。若 $jk(e)=0$，则 $k(e)\in\ker j=\operatorname{im}i$，而把 $e$ 改一个边界不变其 $k$ 像。这证明良定义。

若 $j'(ia)=0$，则 $j(a)=jk(f)$，即 $a-k(f)\in\operatorname{im}i$。写 $a-k(f)=ib$ 后，$ia=i^2b$，属于 $\operatorname{im}i'$。若 $k'([e])=0$，则 $e=j(a)$，故 $[e]=j'(ia)$。若 $x\in D'$ 且 $i'(x)=0$，则 $x=k(e)$，且 $j(x)=0$，所以 $e$ 为闭元而 $x=k'([e])$。各反向包含由 $ji=kj=ik=0$ 给出。因而新图仍是精确偶。

为核对双次数，$D'=i(D)$ 在原 $D$ 的目标位置上编号。若 $i(a)$ 在位置 $(p,q)$，则 $a$ 在 $(p-1,q+1)$，所以 $j'(i(a))=[j(a)]$ 向左移一列、向上移一行。归纳得第 $r$ 页的 $j^r$ 从 $(p,q)$ 送到 $(p-r+1,q+r-1)$。$k^r$ 一直是原连接同态在闭元上的限制，从 $(p,q)$ 到 $(p-1,q)$。于是 $d_r=j^rk^r$ 从 $(p,q)$ 送到 $(p-r,q+r-1)$。

因为每次把 $D$ 换成其在 $i$ 下的像，第 $r$ 页的 $D$ 项是 $D^r_{p,q}=\operatorname{im}\big(H_{p+q}(X_{p-r+1})\to H_{p+q}(X_p)\big)$。固定 $(p,q)$，记 $n=p+q$。当 $r$ 大到 $p-r<0$ 时，$k^r$ 在 $E^r_{p,q}$ 上的目标 $D^r_{p-1,q}$ 为零，因为其定义中最低层是 $X_{p-r}$。由正合性，进入该项的 $j^r$ 满。它来自 $D^r_{p+r-1,q-r+1}$。当 $r$ 同时大到 $p+r-2\ge N$，其定义域是由 $H_n(X_p)$ 映到 $H_n(X)$ 所得的 $F_pH_n(X)$。而其核是 $i^r$ 在 $D^r_{p+r-2,q-r+2}$ 的像，后一群来自 $H_n(X_{p-1})$，故恰为 $F_{p-1}H_n(X)$。充分大时，任何非零列和下一条可能的进出微分之间的列距离都超过过滤长度，所以这些商就是稳定项。

若至多一个过滤商非零，所得总次同调由那个商直接决定。若有多个非零过滤商，还须解决扩张。例如 $\mathbb Z$ 的子群 $m\mathbb Z$ 与总群之间给出过滤商 $\mathbb Z/m$；$\mathbb Z\oplus\mathbb Z/m$ 也可有同样的两个过滤商，但这两个总群不同。

## 12.2 底空间过滤与局部系数

对纤维化 $F\to E\xrightarrow{p}B$，底空间为连通 CW 复形时，将其骨架提升为 $E_p=p^{-1}(B^p)$。沿底空间的一条路径提升各个纤维点，可以在同调上得到两端的纤维同调输运。沿环路时，结果可在原来的群 $H_q(F)$ 上给出非平凡自同构。称这组随点和路径变化的系数为**局部系数系** $\mathcal H_q(F)$。

例如把 $I\times S^1$ 中的 $(1,z)$ 和 $(0,\bar z)$ 粘合，得到一个以圆为底的圆周束。沿底空间的生成环路，纤维被反射一次，故 $H_1(S^1;\mathbb Z)$ 上的输运为乘 $-1$。若用圆的一顶点一边分解，局部系数 $\mathbb Z$ 在一条边的终点贡献是输运后的系数，起点贡献是原系数的负值，所以该系数系的链微分为 $-1-1=-2$。对普通常系数，这一步的微分则为零。

**外部输入定理 12.2（Serre 同调谱序列）**　对以道路连通 CW 复形为底空间的 Serre 纤维化，或相应的局部平凡纤维束，固定系数阿贝尔群 $G$。骨架过滤给出的谱序列具有

$$
E^2_{p,q}\cong H_p(B;\mathcal H_q(F;G)),\qquad
d_r:E^r_{p,q}\to E^r_{p-r,q+r-1},
$$

若底空间单连通，系数系为常值。对有限维底空间，该谱序列的稳定项给出 $H_*(E;G)$ 的过滤商，如命题 12.1。底空间胞腔上纤维的相对辨认及局部系数拼接是这里调用的标准结果。 [Hatcher, *Spectral Sequences in Algebraic Topology*, Theorem 1.3 与 §1.1 的 Fiber Bundles、Local Coefficients](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf#page=8)

## 12.3 逐页计算

对 Hopf 纤维化 $S^1\to S^3\to S^2$，取整系数，$E^2$ 页只有 $p=0,2$ 与 $q=0,1$ 的四个交点各为 $\mathbb Z$。唯一可能的非零微分是

$$
d_2:E^2_{2,0}\longrightarrow E^2_{0,1}.
$$

总空间 $S^3$ 的 $H_1$ 与 $H_2$ 都为零，因此上述同态的余核与核都为零，即它是同构。除去这两项，$(0,0)$ 与 $(2,1)$ 都留到稳定页。前者给出 $H_0(S^3)=\mathbb Z$，后者给出 $H_3(S^3)=\mathbb Z$，每个总次数只有一个非零过滤商，无扩张问题。对于平凡束 $S^1\times S^2$，初始四项相同，但 Künneth 公式给出 $H_1=\mathbb Z$ 和 $H_2=\mathbb Z$，故同一位置的微分必须为零。

也可以从 Hopf 束的两张局部坐标直接看出同调如何消去。以复直线的上图坐标 $u=w/z$ 和下图坐标 $v=z/w$ 写局部单位向量

$$
s_0(u)=\frac{(1,u)}{\sqrt{1+|u|^2}},\qquad
s_1(v)=\frac{(v,1)}{\sqrt{1+|v|^2}}.
$$

在赤道 $|u|=1$，有 $v=1/u=\overline u$，故 $s_1(v)=\overline u\,s_0(u)$。若同一纤维点写成 $\lambda_0s_0(u)=\lambda_1s_1(v)$，则 $\lambda_1=u\lambda_0$。取两个开圆盘 $|u|<2$ 和 $|v|<2$ 覆盖底球，两块总空间分别同胚于开圆盘与纤维圆的积，交叠同胚于开环带与纤维圆的积。交叠的 $H_1$ 有两个生成环路：$\alpha$ 沿赤道走且固定 $\lambda_0=1$，$\beta$ 固定赤道点而沿纤维走。向上图包含将 $\alpha$ 送到零、$\beta$ 送到纤维生成元。向下图包含时由 $\lambda_1=u\lambda_0$，$\alpha,\beta$ 都送到纤维生成元。故 Mayer–Vietoris 的差映射在这些基下是

$$
\mathbb Z^2=H_1(\text{交叠})\longrightarrow
H_1(\text{上块})\oplus H_1(\text{下块})=\mathbb Z^2,\qquad
\begin{pmatrix}0&1\\-1&-1\end{pmatrix}.
$$

矩阵行列式为 $1$。交叠与两块都连通，两块高次同调为零，而交叠的二次同调为 $\mathbb Z$。长正合列因而直接给出总空间的 $H_1=H_2=0$、$H_3\cong H_2(\text{交叠})=\mathbb Z$。交界上相位随赤道转一周，是这个例子与平凡积的局部差别。

再取上面用反射粘合的圆周束。$q=0$ 行是普通圆的两个 $\mathbb Z$；$q=1$ 行由链复形 $\mathbb Z\xrightarrow{-2}\mathbb Z$ 算出，只有 $p=0$ 处留下 $\mathbb Z/2$。由于只存在第 $0,1$ 两列，第 $2$ 页后无微分。于是 $H_0=\mathbb Z$，$H_2=0$，$H_1$ 是 $\mathbb Z/2$ 与 $\mathbb Z$ 的一个扩张，其中商为自由群 $\mathbb Z$，取一个商生成元的提升便分裂，得 $H_1=\mathbb Z\oplus\mathbb Z/2$。

## 练习

<div data-mb-exercise="serre-hopf-coefficients">

**练习 12.1**　对 Hopf 纤维化换用模 $2$ 系数。写出两页间唯一可能的非零微分，并确定稳定页。

</div>

<div data-mb-exercise="serre-rotation-torus">

**练习 12.2**　把本章圆周束的粘合 $z\mapsto\bar z$ 换成旋转 $z\mapsto e^{i\theta}z$。计算其同调，说明总次数一处得到的扩张为何分裂。

</div>

[查看第十二章解答](SOLUTIONS.md#第十二章)

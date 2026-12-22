# 第四章　总变差去噪：哪几块像素会真正变得一样

第三章用相邻像素差的平方来做正则化。平方会让一个很大的跳变变得昂贵，却对极小的起伏几乎不收费；把平方改成绝对值，两者受到的待遇就不同了。一个细小的跳变可能在有限的正则化强度下被压到恰好为零，较大的跳变则可以在同一位置留下，但高度会被压缩。本章从有限图上的去噪问题出发，用边上的有界变量解释为什么跳变可以消失，并给出能直接核对一幅候选图好坏的证书。

## 4.1　用邻接图选择该罚哪些差值

令 $G=(V,E)$ 是有限无向图，顶点是像素或一排标量读数的位置。给每条边任意定一个方向 $e=(e^-,e^+)$，记

$$
(Du)_e=u_{e^+}-u_{e^-},\qquad
\operatorname{TV}(u)=\sum_{e\in E}a_e|(Du)_e|,\qquad a_e>0 .
\tag{4.1}
$$

方向只为写矩阵使用，反转一条边不改变总变差。若用矩形像素阵上的水平、竖直边各算一次，这就是将两个方向绝对差相加的离散总变差；它不是将同一像素的两分量差先组成欧氏长度的另一种离散法。给定读数 $y\in\mathbb R^V$ 和 $\lambda\ge0$，取去噪结果

$$
u_*=\arg\min_{u\in\mathbb R^V}F_y(u),\qquad
F_y(u)=\frac12\|u-y\|_2^2+\lambda\operatorname{TV}(u).
\tag{4.2}
$$

这是这里的有限图 ROF 型模型。数据项直接观察像素，本式不包含第三章的模糊算子。$F_y$ 连续并在 $\|u\|_2\to\infty$ 时趋于无穷大，故取到最小值；第一项严格凸，第二项凸，故解唯一。$\lambda=0$ 时解就是 $y$。无边的单点也不被平滑，因为它没有需要比较的邻点。

## 4.2　给每条边一个有上限的变量

对任意实数 $s$，$c|s|=\max_{|p|\le c}ps$（$c\ge0$）。对每条边各用一次，得

$$
\lambda\operatorname{TV}(u)=\max_{p\in B_\lambda}\langle p,Du\rangle
=\max_{v\in C_\lambda}\langle v,u\rangle,\qquad
B_\lambda=\{p:|p_e|\le\lambda a_e\},\quad
C_\lambda=D^\top B_\lambda.
\tag{4.3}
$$

把 $p$ 看成各边上的有向流量，$(D^\top p)_x$ 是在顶点 $x$ 处流入减去流出。这个比喻只负责解释求和的符号；$p$ 是最优性变量，不是一场随时间演化的物理流动。

**定理 4.1（投影与边流证书）。** 设 $v_*$ 为 $y$ 在闭凸集 $C_\lambda$ 上的欧氏投影，则 $u_*=y-v_*$。等价地，$u$ 是 (4.2) 的解当且仅当存在 $p\in B_\lambda$ 使

$$
u=y-D^\top p,\qquad
p_e(Du)_e=\lambda a_e |(Du)_e|\quad(e\in E).
\tag{4.4}
$$

因此在非零跳变处，$p_e$ 必须取与 $(Du)_e$ 同号的容量端点；在相等像素之间，满足容量限制的任意 $p_e$ 都符合第二式，但仍须与别的边配合满足第一式。

**证明。** $C_\lambda$ 为非空紧凸集。对其中的 $v_*$，投影的判定是 $(y-v_*)\cdot(v-v_*)\le0$ 对所有 $v\in C_\lambda$；对线段 $v_*+t(v-v_*)$ 求单侧导数得必要性，用平方展开可知也是充分条件。故 $v_*$ 在方向 $u=y-v_*$ 上实现 (4.3) 的最大值。选任意满足 $D^\top p=v_*$ 的 $p\in B_\lambda$，各边的差 $\lambda a_e |(Du)_e|-p_e(Du)_e$ 都非负，且总和为零，因而逐条都是零，得到 (4.4)。

反过来，若 (4.4) 成立，则对任何候选 $z$ 有 $\lambda\operatorname{TV}(z)\ge\langle D^\top p,z\rangle$，在 $z=u$ 时取等号。完成平方可得
$$
F_y(z)\ge\tfrac12\|z-y\|_2^2+\langle D^\top p,z\rangle
=F_y(u)+\tfrac12\|z-u\|_2^2.
\tag{4.5}
$$
这既说明 $u$ 确实最优，也给出了最优解周围的下界。$D^\top p$ 由 $y-u$ 唯一定出；若图中有环，$p$ 自身则可能不只一个。证毕。

若候选 $u$ 和可行边流 $p$ 都只算到近似值，也可以量化误差。令
$L_y(p)=\langle y,D^\top p\rangle-\tfrac12\|D^\top p\|_2^2$。直接展开平方可得

$$
F_y(u)-L_y(p)
=\tfrac12\|u-y+D^\top p\|_2^2
+\lambda\operatorname{TV}(u)-\langle p,Du\rangle\ \ge0 .
\tag{4.6}
$$

这就是数据平衡与各边接触两部分的残差。由任意可行 $p$ 都有 $L_y(p)\le F_y(u_*)$，再用 (4.5)，得到
$\tfrac12\|u-u_*\|_2^2\le F_y(u)-F_y(u_*)\le F_y(u)-L_y(p)$。
若这个间隙为零，便不用再靠目测判断是否已经算对。

## 4.3　有限强度就能消掉一条边

**例 4.2（两行同色像素）。** 一幅 $2\times2$ 图，上一行两点读数都是零，下一行两点都是 $b>0$。用水平、竖直的近邻边，权均为一，竖边向下定向。若 $0\le\lambda\le b/2$，在两条竖边取 $p_e=\lambda$，横边取零，则 (4.4) 给出上排两点均为 $\lambda$、下排两点均为 $b-\lambda$。两条竖边的新差值为 $b-2\lambda$，由容量符号核对，两条件同时成立。若 $\lambda\ge b/2$，改取竖边 $p_e=b/2$ 即可，此时四点恰好并到 $b/2$。

若改用 $\tfrac{\lambda}{2}\sum_e|(Du)_e|^2$，按左右对称性和唯一性可知每一行同值。记两行亮度差（下行减上行）为 $\Delta$，对两个行值求导给出 $\Delta=b/(1+2\lambda)$。它会变小，但在任意有限 $\lambda$ 下都还大于零。这个例子说明绝对差正则化为什么能产生真正的同色区，也说明它并不无偏保边：只要 $\lambda>0$，留下的跳变也比原读数小。

## 4.4　不造出新极值，并尊重数据的次序

**命题 4.3（均值、范围和稳定性）。** 记 $T_\lambda(y)=u_*$。对任意连通分量 $A\subset V$，

$$
\sum_{x\in A}u_{*,x}=\sum_{x\in A}y_x,\qquad
\min_{x\in A}y_x\le u_{*,z}\le\max_{x\in A}y_x\quad(z\in A).
\tag{4.7}
$$

若 $y\le\widetilde y$ 逐点成立，则 $T_\lambda(y)\le T_\lambda(\widetilde y)$；并且对于两套遍布同一张图的任意读数，

$$
\|T_\lambda(y)-T_\lambda(\widetilde y)\|_\infty\le\|y-\widetilde y\|_\infty,\qquad
\|T_\lambda(y)-T_\lambda(\widetilde y)\|_2\le\|y-\widetilde y\|_2 .
\tag{4.8}
$$

**证明。** 把 (4.4) 的第一式在分量 $A$ 上求和，每条内边的正负贡献相抵，故平均值不变。若有像素超出其分量的数据范围，把分量内的值裁进这个范围：裁剪不会放大任何邻差，且会严格减小越界像素的平方数据误差。最优解不能有这种改进，故有范围界。

为得到次序，设 $u=T_\lambda(y),\ \widetilde u=T_\lambda(\widetilde y)$，逐点取 $u\wedge\widetilde u$ 和 $u\vee\widetilde u$。对每条边，把端点上的两对值各从小到大排列，再让小的配小的、大的配大的，两项绝对距离之和不会增大：对于 $s\le t$，函数 $r\mapsto |r-s|-|r-t|$ 单调不减，立即给出交叉配对不优于同序配对。因此两幅新图的总变差之和不超过原总和。若某顶点 $u_x>\widetilde u_x$，将两值交换给两套数据所减少的**两项平方**之和为
$2(u_x-\widetilde u_x)(\widetilde y_x-y_x)\ge0$；其余顶点不变。故两目标的总和不会增大。两原图各自最优且唯一，只能有 $u=u\wedge\widetilde u,\ \widetilde u=u\vee\widetilde u$。再用 $T_\lambda(y+c\mathbf 1)=T_\lambda(y)+c\mathbf 1$（平移不改任何邻差），将 $\widetilde y$ 夹在 $y\pm\|y-\widetilde y\|_\infty\mathbf 1$ 之间，得第一条稳定性结论。

最后，$v=y-u,\ \widetilde v=\widetilde y-\widetilde u$ 都属于 $C_\lambda$，且分别使 $u,\widetilde u$ 方向的内积最大。故 $\langle v-\widetilde v,u-\widetilde u\rangle\ge0$，于是
$\|u-\widetilde u\|_2^2\le\langle u-\widetilde u,y-\widetilde y\rangle$。
用 Cauchy–Schwarz 即得第二条稳定性结论。证毕。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（两种误差证书）。** 两个读数为 $(1,7)$，唯一的边从第一点指向第二点，$a_e=2,\ \lambda=1$。求最优图和最优边流。对候选图 $(2,6)$，分别用 $p_e=1$ 与最优边流算出 (4.6) 的间隙，并比较它们给出的欧氏距离误差上界。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（要把整幅图并成一个值，哪些边要够宽）。** 若图连通，设 $\overline y$ 为数据平均值。证明若最优图恒为 $\overline y$，对任意顶点集 $A$ 必有
$$
\left|\sum_{x\in A}(y_x-\overline y)\right|
\le \lambda\sum_{e\in\partial A}a_e ,
$$
其中 $\partial A$ 为恰有一个端点在 $A$ 的边。再考虑中心连接若干叶子的星形图，给出整幅图恒定的充分必要条件，并构造一组边流。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（图唯一，边流不一定唯一）。** 三角形边按 $1\to2\to3\to1$ 定向，权都是一，读数是 $(1,-1,0)$。找出令最优图恒为零的最小 $\lambda$。在 $\lambda=1$ 时写出所有使 (4.4) 成立的边流。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（观测可信度不同）。** 将数据项改为 $\tfrac12\sum_x w_x(u_x-y_x)^2$，其中 $w_x>0$，总变差不变。写出对应的投影范数与最优性证书，并证明每个连通分量的加权均值仍不改变。令 $W=\operatorname{diag}(w_x)$。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（把正则化调大）。** 固定 $y$，令 $u_\lambda=T_\lambda(y)$。证明 $\lambda$ 增大时 $\operatorname{TV}(u_\lambda)$ 不增，$\|u_\lambda-y\|_2$ 不减。再用 (4.5) 证明
$$
\|u_{\lambda_2}-u_{\lambda_1}\|_2
\le\sqrt2\Bigl(\sum_{e\in E}a_e\Bigr)|\lambda_2-\lambda_1|.
$$

</div>

**延伸阅读。** [Rudin、Osher 和 Fatemi 的原论文](https://doi.org/10.1016/0167-2789(92)90242-F)将总变差用于图像去噪。本章使用有限图上的绝对边差，重点是从投影得到可检查的最优性和误差证书。

# 第十八章　换底以后，上同调何时仍是原来的张量

在仿射图上，拟凝聚层换底只是把一个模张量上新底环。对上同调来说，却还要先在重叠图上取核和商；张量不一定与这两个步骤交换。先保留计算上同调的整个 Čech 复形，便能证明平坦换底的比较，也能在一个非平坦纤维上准确指出新截面从哪里来。这个例子中的向量丛本身是平坦的，问题出在换底前已经产生的上同调挠元。

## 18.1　每一项先换底，再问能否交换上同调

设 $A$ 为交换环，$X\to\operatorname{Spec}A$ 分离且拟紧，$\mathcal F$ 为拟凝聚层。对 $A$-代数 $B$，写 $X_B=X\times_A\operatorname{Spec}B$、$\mathcal F_B$ 为拉回。取有限仿射开覆盖 $\mathcal U=(U_i)$。由分离性，每个重交 $U_I=\bigcap_{i\in I}U_i$ 都仿射：两仿射交来自仿射积上对角线的闭子概形，再归纳到多重交。盖在 $X_B$ 上的仿射重交正是 $(U_I)_B$。用有限交错 Čech 复形 $C_A^\bullet$ 计算 $\mathcal F$ 的上同调，如第八、十章；仿射无环覆盖的比较亦可见 [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)。

若 $U_I=\operatorname{Spec}S_I$，设 $M_I=\Gamma(U_I,\mathcal F)$。新图的坐标环是 $S_I\otimes_A B$，新截面模为
$$
M_I\otimes_{S_I}(S_I\otimes_A B)=M_I\otimes_A B .
$$
此识别与限制交换，因为它来自模层的拉回。每一阶是有限直和，所以不论 $B$ 平不平坦，都有复形的同构
$$
C_B^\bullet\cong C_A^\bullet\otimes_A B .
\tag{18.1}
$$
改变的是复形的系数；下面要判断其核、像与张量能否交换。

**定理 18.1（平坦换底）。** 若 $B$ 是平坦 $A$-模，则自然比较映射
$$
H^j(X,\mathcal F)\otimes_A B\longrightarrow H^j(X_B,\mathcal F_B)
$$
对每个 $j\ge0$ 都是同构；不要求 $\mathcal F$ 本身平坦。

**证明。** 对 $C_A^\bullet$ 的循环 $Z^j$、边界 $D^j$，两条短正合列
$$
0\to Z^j\to C_A^j\to D^{j+1}\to0,\qquad
0\to D^j\to Z^j\to H^j(C_A^\bullet)\to0
$$
在与 $B$ 张量后仍正合。第一条及 $D^{j+1}\hookrightarrow C_A^{j+1}$ 的张量单射说明新复形的核、像分别是 $Z^j\otimes_A B,D^j\otimes_A B$；第二条给上同调。以 (18.1) 识别右侧，就得到所述比较映射。它与换仿射覆盖的比较相容，因为在每张图上都从截面拉回定义。这个证法不要求上同调模有限生成。$\square$

这是一类平坦换底定理，参见 [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)。若 $X$ 本身仿射，甚至不需要 $B$ 平坦：没有重叠的正次上同调可计算，零次比较就是模的张量公式。

## 18.2　切掉一个元素时，多出的部分由谁测量

设 $B=A/(t)$。假定乘 $t$ 在 $C_A^\bullet$ 的每一项上都是单射；例如 $X\to\operatorname{Spec}A$ 平坦、$\mathcal F$ 为有限局部自由层，而且 $t$ 在 $A$ 中不是零因子，就满足该条件：在各仿射重交上，截面是平坦环上的有限投射模，因此作为 $A$-模平坦。这个假设不要求 $t$ 在已经取出的上同调群里也单射。

**命题 18.2（主纤维比较列）。** 在该条件下，记 $N[t]=\{n\in N:tn=0\}$，则有自然短正合列
$$
0\longrightarrow H^j(X,\mathcal F)/tH^j(X,\mathcal F)
 \longrightarrow H^j(X_B,\mathcal F_B)
 \xrightarrow{\partial} H^{j+1}(X,\mathcal F)[t]\longrightarrow0 .
\tag{18.2}
$$

**证明。** 按项单射及 (18.1) 给复形的短正合列
$$
0\to C_A^\bullet\xrightarrow{t}C_A^\bullet\longrightarrow C_B^\bullet\to0.
$$
长正合列的一段中，比较映射左边的像是乘 $t$ 的像，连接映射右边的像是乘 $t$ 的核。整理即得 (18.2)。具体地，将纤维上的 $j$ 阶余循环抬成 $\widetilde u$，其微分模 $t$ 为零，故唯一写成 $d\widetilde u=t v$。由逐项单射，$dv=0$，而且 $t[v]=[d\widetilde u]=0$，连接类就是 $[v]$。换提升会给 $v$ 加上边界；换纤维余循环为同调者，可先提升所差的边界再用同样的理由。$\square$

## 18.3　一条由 $t$ 控制的射影直线族

令 $A=k[t]$、$X=\mathbf P^1_A$，两张标准图的坐标为 $x$ 与 $x^{-1}$。在交集上用下列矩阵（从第二张图到第一张图）定义秩二向量丛 $\mathcal E$：
$$
g=\begin{pmatrix}x^{-2}&t x^{-1}\\0&1\end{pmatrix}.
$$
其行列式可逆；第一坐标给子线丛 $\mathcal O_X(-2)$，第二坐标给商 $\mathcal O_X$。试将商的全局截面 $1$ 提升到丛：在两图先取列 $(0,1)^{\mathsf T}$，过渡后的差是 $(t x^{-1},0)^{\mathsf T}$。因此连接映射
$$
H^0(X,\mathcal O_X)=A\longrightarrow H^1(X,\mathcal O_X(-2))=A\cdot[x^{-1}]
$$
在右边的 Čech 基 $[x^{-1}]$ 下就是乘 $t$。由 $H^0(\mathcal O_X(-2))=0$、$H^1(\mathcal O_X)=0$，得 $H^0(X,\mathcal E)=0$、$H^1(X,\mathcal E)\cong A/(t)$。

切到 $t=0$ 后矩阵成为对角阵，纤维上的 $\mathcal E_0$ 是 $\mathcal O(-2)\oplus\mathcal O$。因此 $H^0$ 在纤维上变成 $k$，而换底前的 $H^0$ 本来为零。依 (18.2)，新增截面对应 $H^1(X,\mathcal E)[t]$；具体来说，纤维上新出现的商截面 $1$，其提升的差除以 $t$ 恰给生成类 $[x^{-1}]$。所以这里的失败不是因为丛不平坦，而是因为底环映射 $A\to A/(t)$ 不平坦，而且上同调中留下了可检测到的挠元。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 令 $A=\mathbb Z$，$X=\operatorname{Spec}\mathbb Z[x]$，$\mathcal F$ 是 $\mathbb Z[x]/(2,x)$ 对应的层，$B=\mathbb F_2$。计算换底前后所有上同调，并说明为何这里非平坦换底仍不破坏比较映射。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 对本章的 $\mathcal E$ 换底到 $k[t,t^{-1}]$。分别用定理 18.1 和纤维族本身的过渡矩阵计算上同调，核对两种做法。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 对本章的 $\mathcal E$ 换底到 $B=k[t]/(t^3)$。计算零次与一次上同调作为 $B$-模分别是什么，并在两张图上写出一个非零全局截面的局部列向量。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 对两项复形 $C^0=C^1=k[t]$、唯一微分乘 $t^2$，在 $t=0$ 处计算复形张量后的两个上同调群，并直接用「取微分再除以 $t$」计算从纤维零次群到原来一次群的 $t$-挠部分的连接映射。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 将本章例子中的 $t x^{-1}$ 换成 $(t-1)x^{-1}$。不必分别重做所有 Čech 计算，求整个族的两个上同调群，判断切到 $t=0$ 和切到 $t=1$ 时比较映射在零次是否为同构。

</div>

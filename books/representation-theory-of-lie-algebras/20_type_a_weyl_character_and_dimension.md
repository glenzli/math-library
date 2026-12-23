# 第二十章　用酉群积分读出 A 型 Weyl 特征标

知道最高权以后，还不能直接读出其余权各出现几次。三次张量中的混合模碰巧可以用一次楔积的核来算，但次数一高，这种办法就需要不断猜新的张量映射。本章走一条不依靠猜测的路：先把酉矩阵的积分化成对特征值的积分，算出特征值靠近时体积怎样变化；再用不可约特征标的范数，把那个最高项以下的一切系数一起确定。最后将相等的特征值取极限，得到只需逐对相乘的维数公式。

## 20.1　最高权是首单项式

记 $G=\operatorname{GL}_d(\mathbb C)$，$V=\mathbb C^d$，$d\ge1$。在一组基下，若作用矩阵的各项都是 $g$ 的矩阵元的多项式，就称表示为多项式表示。其在对角矩阵 $\operatorname{diag}(x_1,\ldots,x_d)$ 上的特征标可写成 $\sum_\nu m_\nu x_1^{\nu_1}\cdots x_d^{\nu_d}$，其中 $\nu$ 是非负整数向量，$m_\nu$ 是对应权空间维数。确切地说，对角作用可展开成有限和 $\sum_\nu x^\nu P_\nu$，比较两个独立的对角矩阵相乘的系数，得 $P_\nu P_\eta=0$（$\nu\ne\eta$）、$P_\nu^2=P_\nu$、$\sum_\nu P_\nu=I$；像空间正是上述权空间。这里 $x^\nu$ 表示整条单项式。置换矩阵交换对角元，故特征标对 $x_1,\ldots,x_d$ 对称。

令 $\lambda=(\lambda_1\ge\cdots\ge\lambda_d\ge0)$ 为整数分拆，允许末尾补零；令 $|\lambda|=\sum_j\lambda_j$。记 $L_\lambda$ 为以 $\lambda$ 为最高对角权的多项式不可约模，$\chi_\lambda$ 为其特征标。这里最高权向量由全部严格上三角矩阵单位杀死。以下简述标号为何适用。

* $d=1$ 时，单项式 $x_1^{\lambda_1}$ 本身就是一维表示。$d\ge2$ 时，直接将[第五章](05_highest_weight_classification_for_sl_n.md)的构造用到 $\bigotimes_{j=1}^{d}(\bigwedge^jV)^{\otimes(\lambda_j-\lambda_{j+1})}$，其中 $\lambda_{d+1}=0$。各最高外积相乘给出权 $\lambda$ 的最高向量。该张量模上的标量 $cI$ 按 $c^{|\lambda|}$ 作用，故[第六章](06_quadratic_casimir_and_complete_reducibility.md)的迹零李代数直和分解也受全体李代数保持；矩阵极分解把每个可逆矩阵写成酉矩阵与正 Hermitian 矩阵之积，而两者各是某个复矩阵的指数，故这也是群的直和分解。非零的最高向量投影给出一个多项式模 $L_\lambda$。
* 反过来，不可约多项式模中的中心按标量作用，因此在 $\mathfrak{sl}_d$ 下仍不可约。相邻 $\mathfrak{sl}_2$ 强制最高权坐标之差非负，刚才的多项式展开给出各坐标非负。第五章的 $\mathfrak{sl}_d$ 唯一性以及中心所读出的 $|\lambda|$ 一起给出群表示的唯一性。卡住一个模的不是仅有的相邻差；整体加同一个整数一般还会改变行列式的作用。

按 $x_1,x_2,\ldots,x_d$ 的字典序比较指数。将李代数算子按先降根、再对角、后升根排序：每交换一个乱序相邻对，差是一个少一个算子的交换子，按字长和乱序数归纳即可张成。作用在最高向量上，升根项消失、对角项化成标量，故不可约模由降根字生成。每次降根 $E_{ji}$（$i<j$）把一个单位从靠前坐标 $i$ 移到靠后坐标 $j$。只要至少发生一次，所有移出的源中最小的坐标不会接收到单位，只会下降。因此 $\lambda$ 是字典序最大权，该权空间正是最高直线；$\chi_\lambda$ 的首项是系数为一的 $x^\lambda$。

## 20.2　为什么对特征值积分要乘差的平方

记 $K=U(d)$，$T$ 为其中的对角酉群。分别用总质量为一的 Haar 测度 $dk$ 和 $dt$，后者是各独立圆周测度的乘积。定义
$$
\Delta(x)=\det(x_i^{d-j})_{i,j=1}^{d}=\prod_{i<j}(x_i-x_j).
\tag{20.1}
$$
等号由交替性、总次数与首项决定：每个差都整除左边，左右次数相同，并且字典序最高单项式系数均为一。

**命题 20.1（酉群的 Weyl 积分）。** 对连续的共轭不变函数 $f$，
$$
\int_K f(k)\,dk=\frac{1}{d!}\int_T f(t)|\Delta(t)|^2\,dt .
\tag{20.2}
$$
这里写 $\Delta(t)$ 时取的是 $t$ 的各个对角元。

**证明。** 用映射 $\Phi:K/T\times T\to K$，$(kT,t)\mapsto ktk^{-1}$。如果 $t$ 的对角元互异，那么酉对角化给出每个像点恰 $d!$ 个原像：可以排列特征线；一旦顺序固定，酉标架只差各列相位，已由 $T$ 除去。其余的像点由 $K/T$ 与若干个 $t_i=t_j$ 的子环面之积映出，源实维数至多 $d^2-1$。平滑映射在坐标小块上局部 Lipschitz；用边长 $\varepsilon$ 的立方体覆盖每个紧小块，像的总体积至多为常数乘 $\varepsilon$。用可数小块覆盖，非正则点在 $K$ 中测度为零。

在 $(T,t)$ 取 $K/T$ 的切向量为反 Hermitian 的零对角矩阵 $X$，取 $T$ 的切向量为 $tH$，其中 $H$ 为对角反 Hermitian 矩阵。对曲线 $\exp(sX)t\exp(sH)\exp(-sX)$ 求导，再右乘 $t^{-1}$，得到
$$
X-tXt^{-1}+H .
\tag{20.3}
$$
对角方向不变；一对坐标 $i<j$ 的非对角方向用复数 $X_{ij}$ 表示，$X_{ji}$ 由反 Hermitian 条件决定。这个二维实平面上的导数是乘 $1-t_i/t_j$，实 Jacobian 等于 $|1-t_i/t_j|^2=|t_i-t_j|^2$。乘遍各对便是 $|\Delta(t)|^2$。用迹内积的平移不变度量及 $K/T$ 的商度量，这个计算在任意 $kT$ 都成立，因为共轭是等距变换。正则区内换元给出 (20.2) 右边的形式，只剩一个与 $f$ 无关的常数。取 $f=1$；由 (20.1) 展开，$\Delta$ 的 $d!$ 项在圆周单项式内积中正交，各范数平方是 1，所以 $\int_T|\Delta(t)|^2dt=d!$。常数因此为 $1/d!$。$d=1$ 时这是恒等式。

## 20.3　用最高项与范数锁定行列式商

对任一分拆 $\lambda$，令
$$
A_\lambda(x)=\det(x_i^{\lambda_j+d-j})_{i,j=1}^{d},
\qquad s_\lambda(x)=\frac{A_\lambda(x)}{\Delta(x)} .
\tag{20.4}
$$
$A_\lambda$ 为交替多项式，故分别被各个不同的素因子 $x_i-x_j$ 整除，$s_\lambda$ 是真正的对称多项式。$\lambda_j+d-j$ 严格递减，故 $A_\lambda$ 的首项来自恒等置换。因多项式乘积的首项是各首项的乘积，$s_\lambda$ 的首项是 $x^\lambda$，系数一。对称多项式的首指数必按不增次序排列（否则交换两个坐标得到更大的项）；按次数固定，逐次消去首项可知相应的 $s_\lambda$ 构成该次对称多项式的基。

**定理 20.2（多项式 A 型 Weyl 特征标公式）。** 对任一分拆 $\lambda$，
$$
\chi_\lambda(x)=s_\lambda(x).
\tag{20.5}
$$

**证明。** 在连续的共轭不变函数上取 $K$ 的内积。把 $s_\lambda$ 视为特征值的对称连续函数，(20.2) 中的差平方消去两份分母，故
$$
\langle s_\lambda,s_\eta\rangle_K
=\frac1{d!}\int_T A_\lambda(t)\overline{A_\eta(t)}\,dt
=\begin{cases}1&\lambda=\eta,\\0&\lambda\ne\eta.\end{cases}
\tag{20.6}
$$
两行列式各由 $d!$ 个不同的圆周单项式组成；若指数集合相等，严格递减排列迫使 $\lambda=\eta$，否则没有共同项。

另一个事实是 $\|\chi_\lambda\|_K^2=1$。$L_\lambda$ 限制到 $K$ 仍不可约：若复子空间受 $K$ 保持，求导后受反 Hermitian 矩阵保持，乘 $i$ 后亦受 Hermitian 矩阵保持，再由极分解受 $G$ 保持。对 $\operatorname{End}(L_\lambda)$ 的共轭作用作 Haar 平均得投影到 $\operatorname{End}_K(L_\lambda)$，由 Schur 引理其迹为 1。酉矩阵通过表示所得的特征值都在单位圆上，这可给表示平均内积后直接看出；所以该共轭作用的迹即 $\chi_\lambda\overline{\chi_\lambda}$。

现在按同次 $s_\eta$ 基展开 $\chi_\lambda$。上一节的两个首项相同，因此 $s_\lambda$ 系数为一且没有首项比它更大的项。其余系数的模平方之和若为正，$\|\chi_\lambda\|_K^2$ 就会大于一，矛盾。这证明了 (20.5)。证明没有从最高项单独猜出低次项，也没有用一般根系的 Weyl 公式作为前提。

## 20.4　把特征值并在一起

**推论 20.3（维数公式）。** 在单位元处取特征标，得到
$$
\dim L_\lambda=\prod_{1\le i<j\le d}\frac{\lambda_i-\lambda_j+j-i}{j-i}.
\tag{20.7}
$$

**证明。** 取两两不同实数 $y_1,\ldots,y_d$，将 $x_i=e^{\varepsilon y_i}$ 代入。若 $a_j=\lambda_j+d-j$，展开 $\det(e^{\varepsilon y_i a_j})$ 的每列。选到相同幂次的两列成比例，不贡献；最小可能的总幂次是 $0+\cdots+(d-1)$。 该阶系数由所有这 $d$ 个幂次的列排列给出
$$
\det(y_i^{k})_{i,\,0\le k<d}\ \det(a_j^{k}/k!)_{0\le k<d,\,j}.
$$
两因子都非零。分母完全一样，只换成 $a_j=d-j$。约去第一因子及各阶乘，余下两个 Vandermonde 行列式的比即 (20.7)。这是可消去的零点，不是把 $x_i=1$ 生硬塞入 $0/0$。

例如在 $d=3$，$\lambda=(2,2,0)$ 时，三个因子是 $1,2,3$，得到六维。$\det(V)^2\otimes\operatorname{Sym}^2(V^*)$ 的对角权能逐一读出，最高权是 $(2,2,0)$，维数也是六：它是多项式表示，因为 $\det(V)\otimes V^*$ 可由 $\bigwedge^2V$ 实现。最高向量所在的不可约分量已有六维，因此就是这个表示的全体。于是六个权分成两类：三个 $x_i^2x_j^2$（$i<j$）和三个 $x_i^2x_jx_k$（$\{i,j,k\}=\{1,2,3\}$），各一次。

有关酉群换元可对照 [N. Spronk 的酉群积分讲义](https://www.math.uwaterloo.ca/~nspronk/math763/WeylIntegral.pdf)；行列式特征标与多项式表示可对照 [Etingof 等人的表示论讲义，第 4.20–4.22 节](https://ocw.mit.edu/courses/18-712-introduction-to-representation-theory-fall-2010/pages/lecture-notes/)。下一章不会重新积分，而是直接把已求出的分子沿最末变量展开。

## 习题

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 在 $d=3$ 写出 $\Delta(x)$ 的六个单项式，计算它在三个单位圆乘积上的范数平方，并说明为什么该积分不是把各坐标设成 1。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 对整数 $q\ge0$，证明给 $\lambda$ 每一项加 $q$ 后，对应表示变为 $\det^q\otimes L_\lambda$，维数不变。单独写出 $d=3$、$\lambda=(3,3,3)$ 的特征标。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 取 $\lambda=(m,0,\ldots,0)$，从 (20.7) 化出维数 $\binom{m+d-1}{d-1}$。不引用对称幂不可约，证明 $\operatorname{Sym}^mV$ 就是这个模。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 在 $d=2$、$a\ge b\ge0$ 时，直接化简 $s_{(a,b)}(x,y)$ 为有限和，再求 $L_{(a,b)}$ 的各权与维数。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 令 $d\ge2$，在迹零矩阵空间上定义 $g\cdot B=\det(g)gBg^{-1}$。解释其多项式性，求最高权和维数，进而证明不可约。它的 $(1,\ldots,1)$ 权空间有多大？

</div>

[查看本章完整题解](SOLUTIONS.md#第二十章)

# 第七十四章　从抽象协向量恢复拟阵与顶区图

把平面泛函的取值 $u,w,u-w$ 逐项记下正负。在 $(u,w)=(2,1)$ 时得到 $(+,+,+)$，在 $(-1,1)$ 时得到 $(-,+,-)$。沿二者之间的线段走到 $u=0$，第二项保持正，第一项变成零，第三项此时为负。假如手中只有一张允许出现的符号表，可以检验它是否允许在一个相反的位置指定零，同时保留所有未相反的位置。在[第三十三章](33_realizable_covectors_zonotope_faces_and_tope_distance.md)，线段证明了规则的来源。本章把它作为公理，看一张符号表本身能决定哪些闭集、哪些删收，以及顶区之间怎样走。

## 74.1 把实几何中的四条规则写成公理

设 $E$ 为有限集，符号向量是 $X\in\{-,0,+\}^E$。记 $X^0=\{e:X_e=0\}$，其补集为支撑。复合、分离集和偏序沿用第三十三章的约定。
$$
 (X\diamond Y)_e=
 \begin{cases}X_e,&X_e\ne0,\\Y_e,&X_e=0,\end{cases}\quad
 S(X,Y)=\{e:X_e=-Y_e\ne0\},\quad
 X\preceq Y\ \Longleftrightarrow\
 \bigl(X_e\ne0\Longrightarrow X_e=Y_e\bigr)\ \text{对所有 }e\in E.
\tag{74.1}
$$
在 $S(X,Y)$ 外，两种次序的复合相同。其中允许一方为零而另一方非零，此时复合取非零的符号。

**定义 74.1（协向量公理）。** 若 $\mathcal L\subseteq\{-,0,+\}^E$ 满足以下四条，称 $(E,\mathcal L)$ 为有向拟阵，$\mathcal L$ 中的向量称为协向量。

1. $\mathbf0\in\mathcal L$。
2. 若 $X\in\mathcal L$，则 $-X\in\mathcal L$。
3. 若 $X,Y\in\mathcal L$，则 $X\diamond Y\in\mathcal L$。
4. 若 $X,Y\in\mathcal L$ 且 $e\in S(X,Y)$，则存在 $Z\in\mathcal L$ 满足 $Z_e=0$，并且对每个 $f\notin S(X,Y)$ 有 $Z_f=(X\diamond Y)_f$。这条称为**强消去**。

任意实向量族 $(v_e)_{e\in E}$ 的符号族 $\{(\operatorname{sgn}\ell(v_e))_{e\in E}:\ell\text{ 为实线性泛函}\}$ 满足这四条，证明就是命题 33.1 的微移与线段论证。允许零列时，相应符号恒为零，微移仍保持这些坐标，且强消去不会选到它们。称具有这类表示的有向拟阵**可实实现**。协向量公理的标准陈述见 [Richter-Gebert、Ziegler，《Oriented Matroids》，《Handbook of Discrete and Computational Geometry》第三版，§6.2.1](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/RiGebertZiegler%3AOM-Handbook.pdf#page=8)。

## 74.2 知道哪些位置必须为零，就知道普通拟阵

对 $A\subseteq E$，若某位置在所有于 $A$ 上为零的协向量中也为零，就把这个位置放入 $A$ 的闭包。具体写成
$$
 \operatorname{cl}_{\mathcal L}(A)=\bigcap_{\substack{X\in\mathcal L\\ A\subseteq X^0}}X^0.
\tag{74.2}
$$
交至少有一项，因为 $\mathbf0^0=E$。又因为 $(X\diamond Y)^0=X^0\cap Y^0$，有限交仍是一个协向量的零集。于是 (74.2) 是包含 $A$ 的最小协向量零集，直接给出闭包包含 $A$、单调且幂等。

**定理 74.2（底层拟阵）。** (74.2) 是一个普通拟阵的秩闭包。它的闭集恰是协向量零集，它的独立集恰是满足 $e\notin\operatorname{cl}_{\mathcal L}(I\setminus\{e\})$ 对每个 $e\in I$ 成立的集合 $I$。当 $\mathcal L$ 来自实向量族时，所得就是该向量族的线性拟阵。

**证明。** 暂记 $\operatorname{cl}_{\mathcal L}=\operatorname{cl}$。先证如下闭包交换性质。
$$
 e\in\operatorname{cl}(A\cup\{f\})\setminus\operatorname{cl}(A)
 \quad\Longrightarrow\quad
 f\in\operatorname{cl}(A\cup\{e\}).
\tag{74.3}
$$
若 $e=f$ 就用闭包含有自身。否则取协向量 $X$ 在 $A$ 上为零且 $X_e\ne0$，则必有 $X_f\ne0$，否则与假设的第一项矛盾。若结论不成立，可取协向量 $Y$ 在 $A$ 和 $e$ 上为零、$Y_f\ne0$。必要时把 $Y$ 换成 $-Y$，使 $Y_f=-X_f$。于 $f$ 强消去得 $Z$。$A$ 上的坐标都在分离集外且两端为零，因此 $Z$ 在 $A$ 上为零。$e$ 处是一方非零、另一方为零，也在分离集外，故 $Z_e=X_e\ne0$。而 $Z_f=0$，所以 (74.2) 将排除 $e\in\operatorname{cl}(A\cup\{f\})$，矛盾。

现在用 (74.3) 验证独立集公理。所定义的独立集族含空集且对子集封闭。对独立集 $I$ 与 $e\notin I$，$I\cup\{e\}$ 独立恰当且仅当 $e\notin\operatorname{cl}(I)$。充分性需检查原来的元素。若某个 $i\in I$ 落在 $\operatorname{cl}((I\setminus\{i\})\cup\{e\})$，由于 $i\notin\operatorname{cl}(I\setminus\{i\})$，对 $i,e$ 使用 (74.3) 就会得到 $e\in\operatorname{cl}(I)$。必要性直接检查新元素。

若独立集 $J$ 被包含在 $\operatorname{cl}(B)$ 中，则 $|J|\le |B|$。为证此事，把 $J$ 的元素逐个放进一份大小始终为 $|B|$ 的名单，起初名单是 $B$，保持其闭包不变。已经放入的元素组成 $J_0\subseteq J$。下一个 $e\in J\setminus J_0$ 若已在当前名单 $B'$ 里，就直接标记。否则 $e$ 在 $\operatorname{cl}(B')$ 中、却不在 $\operatorname{cl}(J_0)$ 中；取一个极小的非空集 $D\subseteq B'\setminus J_0$，使 $e\in\operatorname{cl}(J_0\cup D)$。用任一 $f\in D$ 和 $A=J_0\cup(D\setminus\{f\})$ 代入 (74.3)，得到 $f\in\operatorname{cl}(A\cup\{e\})$。在名单里用 $e$ 替代 $f$ 后，旧名单整体落在新名单的闭包中，而新名单也包含在旧闭包中。因此换位保持闭包和大小。最后名单含有整个 $J$，即得大小界。

于是若独立集 $I,J$ 满足 $|I|<|J|$，必有 $e\in J\setminus\operatorname{cl}(I)$ 可添入 $I$，这就是[第一章的独立集增广](01_introduction_to_matroid_theory.md)。再取 $A$ 内任一极大独立集 $I$，每个未选的 $e\in A$ 都在 $\operatorname{cl}(I)$ 中，故 $\operatorname{cl}(A)=\operatorname{cl}(I)$。添入不在此闭包中的元素增加秩；添入在此闭包中的元素后，大小界保证独立集仍至多有 $|I|$ 个元素。因此 (74.2) 恰等于拟阵的秩闭包，闭集正是协向量零集。在实表示中，(74.2) 选出的正是满足 $v_e\in\operatorname{span}\{v_a:a\in A\}$ 的位置：一个向量若不在该张成空间里，可用在该空间上为零的泛函检出它。

特别地，全部协向量都在 $e$ 处为零，恰当且仅当 $e$ 是底层拟阵的环元。非零协向量中，支撑按包含关系极小的称为**带符号余回路**。它的零集是极大真闭集，即拟阵的超平面，故支撑是[普通余回路](26_binary_matroids_circuit_cocircuit_parity.md)。每个这样的支撑恰有一对互反符号。若同一极小支撑上两向量不相等也不互反，它们的同号处与反号处都非空。在一个反号处强消去，会保留某个同号处的非零符号并缩小支撑，与极小性矛盾。

## 74.3 删除让符号自由，收缩先把符号设零

令 $A\subseteq E$ 且 $F=E\setminus A$。删除和收缩的协向量分别为
$$
 \mathcal L\setminus A=\{X|_F:X\in\mathcal L\},\qquad
 \mathcal L/A=\{X|_F:X\in\mathcal L,\ A\subseteq X^0\}.
\tag{74.4}
$$
删除只丢掉坐标；收缩先限制原协向量在这些坐标为零。另可在指定的一组位置同时翻转全体协向量的符号，称为**重定向**。

**命题 74.3（符号删收与普通删收相容）。** (74.4) 的两个符号族都是有向拟阵，底层拟阵分别是 $M\setminus A$ 和 $M/A$。重定向也保留协向量公理，且保持底层拟阵。

**证明。** 限制与取反、复合相容，也保留零向量。若两限制后符号在 $F$ 的一个坐标相反，取产生它们的原协向量，在这个坐标强消去。限制后的分离集就是原分离集与 $F$ 的交，故所得符号能作删除的证人。对于收缩，所取两个原协向量在 $A$ 上都为零，这些坐标处于分离集外，强消去的证人也在 $A$ 上为零，故限制后仍在收缩的符号族中。

给定 $B\subseteq F$，把 (74.2) 应用于两个符号族。删除要求原协向量在 $B$ 上为零，给出闭包 $\operatorname{cl}_M(B)\setminus A$。收缩要求原协向量同时在 $A$ 与 $B$ 上为零，给出 $\operatorname{cl}_M(A\cup B)\setminus A$。由[第四章的删收秩公式](04_matroid_contraction_rank.md)，这正是普通删收的闭包。最后，重定向与复合、整体取反都可交换，既不改分离集也不改零集，所以强消去和 (74.2) 都与之相容。

例如对于章首的 $(u,w,u-w)$，删第三坐标后 $(u,w)$ 可取九种符号。收缩却要求 $u=w$，所以只留下 $(0,0),(+,+),(-,-)$。底层拟阵从三元素秩二得到一个秩一的平行对，这与普通收缩一致。

## 74.4 顶区之间可以每次只翻一个符号

称 $\preceq$ 下的极大协向量为**顶区符号**（tope）。它恰在每个非环元上非零。确实，若 $T_e=0$ 且 $e$ 不是环元，可取 $Y_e\ne0$，复合 $T\diamond Y$ 就严格扩张 $T$；反之，当环元之外的符号全非零时，已经没有可再填的位置。因此对任意协向量 $X$ 与顶区符号 $T$，$X\diamond T$ 仍是顶区符号。

两个不同的非环元 $e,f$ 平行，恰当且仅当在所有协向量上有固定的 $\varepsilon\in\{+1,-1\}$ 使 $X_f=\varepsilon X_e$（把符号读作 $-1,0,1$）。确实，平行时两者互在对方的单点闭包，故总是同时为零或同时非零。若非零时存在两种相对符号，取相应的 $X,Y$，必要时取反 $Y$，使它们在 $e$ 处相反但在 $f$ 处同号非零。强消去 $e$ 会留下 $f$ 的非零符号，违反 $f\in\operatorname{cl}(\{e\})$。反向由 (74.2) 直接推出互在单点闭包。故简单性在符号表上就是没有恒为零的坐标，也没有总是同号或总是反号的两个不同坐标。

**定理 74.4（简单有向拟阵的顶区距离）。** 设有向拟阵的底层拟阵简单。以顶区符号为点、恰差一个坐标的两点为边，则任意顶区符号 $T,U$ 的图距离为 $|S(T,U)|$。每条边也可由一条仅在这一坐标为零的公共协向量来识别。

**证明。** 对只差一位 $e$ 的两点强消去 $e$，其余坐标都保留共同符号，得所需协向量。反之，若有一条协向量仅在 $e$ 处为零，选一条在 $e$ 处非零的协向量，用它及其反号分别填补该零，就得到一对只在这一位取相反符号的顶区。每条边只翻一位，所以任意由 $T$ 到 $U$ 的路径都至少有 $|S(T,U)|$ 步。

若 $T\ne U$，在满足 $\varnothing\ne S(T,W)\subseteq S(T,U)$ 的顶区符号 $W$ 中，取一个使 $D=S(T,W)$ 的大小最小的，$U$ 本身就是候选。若 $D$ 至少有两个元素，取不同的 $e,f\in D$。对 $T,W$ 消去 $e$ 得 $Z$，在 $D$ 外保留共同符号，且 $Z_e=0$。若 $Z$ 在 $D\setminus\{e\}$ 的某处非零，令 $X=Z$。否则，由简单性 $f\notin\operatorname{cl}(\{e\})$，可取 $Y_e=0,Y_f\ne0$ 的协向量，令 $X=Z\diamond Y$。这两种情形中，$X$ 在 $D$ 外仍与 $T,W$ 一致，在 $e$ 处仍为零，且在某个 $g\in D\setminus\{e\}$ 处非零。

若 $X_g=W_g$，则顶区符号 $X\diamond T$ 与 $T$ 的分离集包含 $g$、漏掉 $e$。若 $X_g=T_g$，则顶区符号 $X\diamond W$ 与 $T$ 的分离集包含 $e$、漏掉 $g$。两种分离集都包含于 $D$，都会给出一个更小的非空候选，矛盾。所以 $|D|=1$。从 $T$ 沿这条边到 $W$，与 $U$ 的距离计数少一，迭代即得长度 $|S(T,U)|$ 的路径。

若底层有平行对，一位翻转图可能断开。例如 $\{\mathbf0,(+,+),(-,-)\}$ 的两个顶区相差两位，没有一位翻转边。删去环元并在每个平行类只保留一个坐标后，保留的顶区符号可按固定的相对符号唯一还原。于是应按翻转的平行类计步。在更一般的符号系统中，类似的一位翻转距离可参见 [Bandelt、Chepoi、Knauer，《COMs: Complexes of oriented matroids》，命题 2](https://doi.org/10.1016/j.jcta.2018.01.002)。

## 74.5 一个符号系统可以超出直线排列

伪直线是射影平面中能由自同胚送到射影直线的简单闭曲线。在伪直线排列中，任意两条曲线在恰好一个点横穿相交。把排列提升到球面 $S^2$，选定每条提升曲线的正负两侧，各个胞腔便得到一个符号向量。若没有所有伪直线共有的交点，则按拓扑表示定理，由这些符号向量补入 $\mathbf0$ 得到秩三有向拟阵。[Richter-Gebert、Ziegler，§6.1.4 的秩三构造](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/RiGebertZiegler%3AOM-Handbook.pdf#page=6) [定理 6.2.4](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/RiGebertZiegler%3AOM-Handbook.pdf#page=11)

Ringel 的九条伪直线两两相交而无三线共点，但这个排列的胞腔分解无法由九条射影直线实现。固定第 $i$ 位为零，在第 $i$ 条提升曲线上，一个交点有两位为零，两条相邻弧的符号恰是把另一个零分别补成正负所得的单零符号。因胞腔由符号唯一确定，符号偏序便给出这些交点与弧的邻接及其循环次序，再取对跖商即得到射影交叉次序。任何实向量实现都会在射影平面中给出具有相同胞腔符号及偏序的直线排列，也就会给出同一胞腔分解。所以该有向拟阵不可实实现。[同文图 6.1.2 及其前后的不可伸直结论](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/RiGebertZiegler%3AOM-Handbook.pdf#page=6)

它的底层普通拟阵是均匀拟阵 $U_{3,9}$。任意两条伪直线的交点给出恰在这两位为零的协向量，因此任意第三位不在这两位的闭包。由定理 74.2，每三个元素都独立。因为无三线共点，只有全零协向量能在给定的三位上均为零，因此任何三元素集的闭包都是全底集，普通拟阵的秩恰为三。对九个互异的实数 $t_i$ 取列 $(1,t_i,t_i^2)^\mathsf T$，任意三列的 Vandermonde 行列式非零，给出这个普通拟阵的实矩阵表示。要实现给定定向，还必须满足全部胞腔符号。

## 习题

<div data-mb-exercise="ch74-ex01">

**练习 74.1。** 在 $E=\{a,b,c\}$ 上取 $\mathcal L=\{(s,t,0):s,t\in\{-,0,+\}\}$。直接核对四条公理，列出闭集、底层拟阵的基和顶区符号。

</div>

<div data-mb-exercise="ch74-ex02">

**练习 74.2。** 取实向量族 $v_a=(1,0),v_b=(0,1),v_c=(1,-1),v_d=(2,0)$。分别求删去 $a$ 和收缩 $a$ 后的协向量数、底层拟阵秩与环元。再验证对不交集合 $A,B$，先删 $A$ 再收缩 $B$ 与先收缩 $B$ 再删 $A$ 给出同一符号族。

</div>

<div data-mb-exercise="ch74-ex03">

**练习 74.3。** 在四个坐标上取零向量和所有负号个数为偶数的满支撑符号向量。核对前三条协向量公理，找出一对向量使强消去失败，并算出该系统的零集所确定的普通拟阵。

</div>

<div data-mb-exercise="ch74-ex04">

**练习 74.4。** 对 $v_1=(1,0),v_2=(0,1),v_3=(1,1)$，列出所有顶区符号，求从 $(+,-,+)$ 到 $(-,+,-)$ 的全部最短顶区路径。对其中一条给出每条边共有的那个单零协向量。

</div>

<div data-mb-exercise="ch74-ex05">

**练习 74.5。** 重新证明：对任一有向拟阵，删去环元并在每个平行类保留一个代表后，整个协向量族（不只顶区）都可以由保留坐标和类内固定的相对符号恢复。由此说明以「相差一个平行类」为邻接时，顶区距离等于相反的类数，且答案不依赖各类代表的选择。

</div>

[本章习题解答](SOLUTIONS.md#第七十四章题解)

# 第三章　线性映射、矩阵与换基

把平面上的箭头关于横轴翻折，向右的箭头不变，向上的箭头变成向下。若改用一对斜箭头 $(1,1)$、$(1,-1)$ 来描述同一个平面，翻折却变成了交换这两支箭头。于是，一种记法说「第一项不变，第二项变号」，另一种记法说「交换两项」。两条规则看起来不同，但只要用在同一支箭头上，算出的就是同一个像。再想一步：如果翻折后还要做另一个变换，前一步算出的两个数能不能直接交给后一步？这要看前一步用哪一对箭头记录结果，也要看后一步把这两个数理解成哪一对箭头的系数。要弄清这些问题，先得把作用在向量上的映射与作用在坐标上的计算分开。

## 先确定映射，再做计算

翻折能由少数箭头的去向决定，并不只是因为平面是二维的。对任意映射，即使知道它在两支箭头上的值，也不能据此猜出它在两支箭头之和上的值。翻折的特别之处在于：先组合再翻折，与先翻折再按原来的系数组合，结果相同。

**定义 3.1（线性映射）**　设 $V,W$ 是有限维实向量空间。若映射 $T:V\to W$ 对任意 $u,v\in V$ 和 $a,b\in\mathbb R$ 都满足
$$
T(au+bv)=aT(u)+bT(v),
$$
则称 $T$ 为线性映射。$V$ 是定义域，$W$ 是陪域；这里不要求 $W$ 中每个向量都能取到。

取 $a=b=0$ 得 $T(0)=0$，取 $a=b=1$ 得可加性，取 $b=0$ 得数乘相容。开头的翻折 $R(x,y)=(x,-y)$ 满足定义：两向量线性组合的第一分量不变，第二分量取负，等于将各自的第二分量先取负再组合。相反，沿非零向量平移连零向量都不保持，因此不是线性映射。保持零向量也不够：$f(x)=x^2$ 满足 $f(0)=0$，却有 $f(2\cdot1)=4\ne 2f(1)$。

有序基是排定次序的一组基。若 $(v_1,\ldots,v_n)$ 线性无关且张成 $V$，则每个 $v\in V$ 都能唯一写成 $\sum_{j=1}^n x_jv_j$：张成保证存在，两种写法相减后用线性无关性，就得到各项系数相同。零空间的基是空组，空和按零向量处理。

**命题 3.1（指定基向量的像）**　设 $V,W$ 是有限维实向量空间，$(v_1,\ldots,v_n)$ 是 $V$ 的有序基。任给 $w_1,\ldots,w_n\in W$，存在唯一的线性映射 $T:V\to W$ 满足 $T(v_j)=w_j$，$1\le j\le n$。这些 $w_j$ 不必线性无关，也不必张成 $W$。

**证明。** 若这样的 $T$ 存在，反复使用可加性和数乘相容，就必须有
$$
T\Bigl(\sum_{j=1}^n x_jv_j\Bigr)=\sum_{j=1}^n x_jw_j.
$$
空和的情形由 $T(0)=0$ 保证。这给出了唯一可能的规则。反过来，用此式定义 $T$，因为基展开唯一，右边不依赖别的选择。若 $u,v$ 的展开系数分别为 $x_j,y_j$，则 $au+bv$ 的展开系数为 $ax_j+by_j$，代入右边便得 $aT(u)+bT(v)$。取 $v_j$ 本身时，只有第 $j$ 个系数为 $1$，所以 $T(v_j)=w_j$。因此这条规则确实给出所求映射。

## 坐标同构与矩阵的列

抽象向量没有天生的第一分量、第二分量。选定有序基以后，才可以用一列数字记录它；换了基，即使向量没动，数字也可能变。

**定义 3.2（坐标同构）**　设 $V$ 是有限维实向量空间，$\mathcal B=(v_1,\ldots,v_n)$ 是 $V$ 的有序基。若 $v=\sum_j x_jv_j$，定义
$$
\kappa_{\mathcal B}:V\to\mathbb R^n,\qquad
v\longmapsto [v]_{\mathcal B}=(x_1,\ldots,x_n)^{\mathsf T}.
$$
由于线性组合的系数就是原系数的同一线性组合，$\kappa_{\mathcal B}$ 是线性的。基展开唯一，而每个列 $x$ 都能还原为 $\sum_j x_jv_j$，所以它也是双射。双射的线性映射称为**线性同构**。这里 $\mathbb R^0$ 仅含一个空列；行数或列数为零的矩阵没有条目，但仍保留其尺寸。

**定义 3.3（线性映射的矩阵）**　设 $T:V\to W$ 是有限维实向量空间之间的线性映射，$\mathcal B=(v_1,\ldots,v_n)$ 和 $\mathcal C=(w_1,\ldots,w_m)$ 分别是 $V,W$ 的有序基。记
$$
[T]_{\mathcal C\leftarrow\mathcal B}
=\begin{pmatrix}[T(v_1)]_{\mathcal C}&\cdots&[T(v_n)]_{\mathcal C}\end{pmatrix}
\in\mathbb R^{m\times n}.
$$
箭头右端是输入基，左端是输出基。第 $j$ 列不是抽象向量 $T(v_j)$ 本身，而是它在输出基下的坐标。

**命题 3.2（坐标运算）**　设 $V,W$ 是有限维实向量空间，$\mathcal B,\mathcal C$ 分别为它们的有序基，$T:V\to W$ 线性。$A=[T]_{\mathcal C\leftarrow\mathcal B}$ 是唯一满足下式的 $m\times n$ 矩阵，其中 $n=\dim V$、$m=\dim W$：
$$
[T(v)]_{\mathcal C}=A[v]_{\mathcal B}\qquad(v\in V).
$$
固定两组基后，每个 $m\times n$ 实矩阵都对应唯一的线性映射 $V\to W$。

**证明。** 若 $[v]_{\mathcal B}=(x_1,\ldots,x_n)^{\mathsf T}$，则由 $T$ 和取坐标的线性性，
$$
[T(v)]_{\mathcal C}
=\sum_{j=1}^n x_j[T(v_j)]_{\mathcal C}
=A[v]_{\mathcal B}.
$$
反过来，逐一取 $v=v_j$，输入列只有第 $j$ 项为 $1$，等式就指定了矩阵的第 $j$ 列。给定任意矩阵，也可以把每一列用 $\kappa_{\mathcal C}^{-1}$ 还原成 $W$ 中的向量，再把它指定为相应基向量的像。命题 3.1 保证恰有一个线性映射实现这些指定。

**例题 3.1（记录多项式在两点的取值）**　设 $\mathcal P_2$ 是次数不超过二的实多项式空间，含零多项式。令 $T:\mathcal P_2\to\mathbb R^2$ 为 $T(p)=(p(0),p(1))$。求它在输入基 $\mathcal B=(1,t,t^2)$、输出基 $\mathcal C=((1,1),(0,1))$ 下的矩阵，并用矩阵求 $T(2-t+3t^2)$。

**解。** 在固定点取值与加法、数乘相容，故 $T$ 线性。多项式的系数唯一，给出输入基；输出基的展开是 $(r,s)=r(1,1)+(s-r)(0,1)$，也唯一。三个输入基向量依次映到 $(1,1),(0,1),(0,1)$，所以
$$
A=\begin{pmatrix}1&0&0\\0&1&1\end{pmatrix},\qquad
A\begin{pmatrix}2\\-1\\3\end{pmatrix}=\begin{pmatrix}2\\2\end{pmatrix}.
$$
结果是 $\mathcal C$ 坐标，还原成向量为 $2(1,1)+2(0,1)=(2,4)$，与直接在 $0,1$ 处代入的结果一致。

## 合成、单位映射与逆

**命题 3.3（合成与矩阵乘法）**　设 $U,V,W$ 是有限维实向量空间，分别取有序基 $\mathcal B,\mathcal C,\mathcal D$。若 $T:U\to V$、$S:V\to W$ 都线性，则 $S\circ T$ 线性，且
$$
[S\circ T]_{\mathcal D\leftarrow\mathcal B}
=[S]_{\mathcal D\leftarrow\mathcal C}[T]_{\mathcal C\leftarrow\mathcal B}.
$$

**证明。** 先对 $T$、再对 $S$ 使用线性等式，得到 $S(T(au+bv))=aS(T(u))+bS(T(v))$，所以合成线性。记 $A=[T]_{\mathcal C\leftarrow\mathcal B}$、$B=[S]_{\mathcal D\leftarrow\mathcal C}$，设 $m=\dim V$。对 $\mathcal B$ 的第 $j$ 个向量 $u_j$，若 $\mathcal C=(v_1,\ldots,v_m)$，则
$$
T(u_j)=\sum_{k=1}^m A_{kj}v_k,\qquad
S(T(u_j))=\sum_{k=1}^m A_{kj}S(v_k).
$$
取后一式的 $\mathcal D$ 坐标的第 $i$ 项，得到 $\sum_{k=1}^m B_{ik}A_{kj}$。这正是矩阵乘积 $BA$ 的第 $i$ 行第 $j$ 列，因此合成矩阵就是 $BA$。

乘积中右边的矩阵先作用。尤其要检查，右边吐出的坐标和左边读入的坐标是否使用**同一组有序基**。行列数相配，只能保证数值乘积可以计算，不能保证它表示所要的合成。

**命题 3.4（单位与可逆）**　设 $V,W$ 是有限维实向量空间，$\mathcal B,\mathcal C$ 分别是它们的有序基，$T:V\to W$ 线性，$A=[T]_{\mathcal C\leftarrow\mathcal B}$。记 $n=\dim V$。恒等映射 $\operatorname{id}_V:v\mapsto v$ 满足 $[\operatorname{id}_V]_{\mathcal B\leftarrow\mathcal B}=I_n$。此外，$T$ 是双射，当且仅当 $\dim W=n$ 且 $A$ 有双侧逆，即存在 $D$ 满足 $DA=AD=I_n$。此时 $T^{-1}$ 线性，且
$$
[T^{-1}]_{\mathcal B\leftarrow\mathcal C}=A^{-1}.
$$

**证明。** 恒等映射的第 $j$ 列是第 $j$ 个基向量自己的坐标，所以对角线上为 $1$，其余为 $0$；$I_0$ 是 $0\times0$ 的单位矩阵。

若 $T$ 是双射，$\mathcal B$ 中各向量的像张成 $W$，因为每个 $w\in W$ 都有原像，而原像可用 $\mathcal B$ 展开。这些像也线性无关：若 $\sum_j a_jT(v_j)=0$，由线性性和单射性得 $\sum_j a_jv_j=0$，所以各 $a_j=0$。因此这些像是 $W$ 的一组基；同一有限维空间的任意两组基长度相同，故 $\dim W=n$。对任意 $y,z\in W$，有
$$
T\bigl(aT^{-1}(y)+bT^{-1}(z)\bigr)=ay+bz \qquad(a,b\in\mathbb R).
$$
由原像唯一，$T^{-1}$ 线性。把 $T^{-1}\circ T=\operatorname{id}_V$ 和 $T\circ T^{-1}=\operatorname{id}_W$ 写成矩阵等式，就得到双侧逆。

反过来，若 $A$ 是方阵且有双侧逆 $D$，由命题 3.2，$D$ 在输入基 $\mathcal C$、输出基 $\mathcal B$ 下表示一个线性映射 $S:W\to V$。由合成公式及矩阵对映射的唯一刻画，$S\circ T=\operatorname{id}_V$，$T\circ S=\operatorname{id}_W$。前式保证 $T$ 单射，后式保证 $T$ 满射，且 $S=T^{-1}$。

不同维数之间，一侧是恒等并不够。例如 $T:\mathbb R\to\mathbb R^2$ 取 $T(t)=(t,0)$，$S:\mathbb R^2\to\mathbb R$ 取 $S(x,y)=x$。则 $S\circ T=\operatorname{id}_{\mathbb R}$，但反过来 $T\circ S(x,y)=(x,0)$，把 $(0,1)$ 送到了零向量。

## 换基时，坐标往哪个方向走

换基不移动向量。它把同一个向量用一组基写出的坐标列，改写成用另一组基写出的坐标列。因此，负责这一步的抽象映射恰好是恒等映射，不过它的输入基和输出基不必相同。

**定义 3.4（换基矩阵）**　设 $\mathcal B,\mathcal B'$ 是同一有限维实向量空间 $V$ 的两组有序基。从 $\mathcal B$ 坐标到 $\mathcal B'$ 坐标的换基矩阵为
$$
P_{\mathcal B'\leftarrow\mathcal B}=[\operatorname{id}_V]_{\mathcal B'\leftarrow\mathcal B},
\qquad
[v]_{\mathcal B'}=P_{\mathcal B'\leftarrow\mathcal B}[v]_{\mathcal B}.
$$
它的第 $j$ 列是 $\mathcal B$ 的第 $j$ 个向量在 $\mathcal B'$ 下的坐标。若手上写的是**新基向量在旧基下的坐标**，把这些列排起来得到的反而是**从新坐标到旧坐标**的矩阵。由于恒等映射的逆还是它自己，命题 3.4 给出
$$
P_{\mathcal B'\leftarrow\mathcal B}^{-1}=P_{\mathcal B\leftarrow\mathcal B'}.
$$

**命题 3.5（定义域与陪域分别换基）**　设 $T:V\to W$ 是有限维实向量空间之间的线性映射。设 $\mathcal B,\mathcal B'$ 是 $V$ 的有序基，$\mathcal C,\mathcal C'$ 是 $W$ 的有序基。若 $A=[T]_{\mathcal C\leftarrow\mathcal B}$，则
$$
[T]_{\mathcal C'\leftarrow\mathcal B'}
=P_{\mathcal C'\leftarrow\mathcal C}\,A\,P_{\mathcal B\leftarrow\mathcal B'}.
$$

**证明。** 要使用旧矩阵 $A$，先把新输入坐标变成旧输入坐标。用完 $A$，再把旧输出坐标变成新输出坐标。对任意 $v\in V$，这三步写成
$$
[T(v)]_{\mathcal C'}
=P_{\mathcal C'\leftarrow\mathcal C}[T(v)]_{\mathcal C}
=P_{\mathcal C'\leftarrow\mathcal C}A[v]_{\mathcal B}
=P_{\mathcal C'\leftarrow\mathcal C}A P_{\mathcal B\leftarrow\mathcal B'}[v]_{\mathcal B'}.
$$
由坐标运算的唯一性，乘在 $[v]_{\mathcal B'}$ 左侧的就是所求矩阵。

**例题 3.2（两端同时换基）**　在例题 3.1 中，把输入基改为 $\mathcal B'=(1,t,t^2-t)$，输出基改为标准基 $\mathcal C'=((1,0),(0,1))$。求新矩阵。

**解。** $a+bt+ct^2=a+(b+c)t+c(t^2-t)$，且比较系数可知这种展开唯一，所以 $\mathcal B'$ 确实是基。将新输入基向量写成旧输入坐标，将旧输出基向量写成新输出坐标，分别得到
$$
P=P_{\mathcal B\leftarrow\mathcal B'}=\begin{pmatrix}1&0&0\\0&1&-1\\0&0&1\end{pmatrix},
\qquad
Q=P_{\mathcal C'\leftarrow\mathcal C}=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$
先算 $AP$，再左乘 $Q$：
$$
AP=\begin{pmatrix}1&0&0\\0&1&0\end{pmatrix},
\qquad QAP=\begin{pmatrix}1&0&0\\1&1&0\end{pmatrix}.
$$
第三列变成零，是因为新基的第三个多项式在 $0,1$ 处都取零。原来的 $p=2-t+3t^2$ 在新输入基下的坐标为 $(2,2,3)^{\mathsf T}$，乘新矩阵得到 $(2,4)^{\mathsf T}$，这次是标准坐标。矩阵变了，取值映射和算出的像都没有变。

## 端同态与相似

线性映射 $T:V\to V$ 称为**端同态**。它的输入和输出在同一个空间，因此可以约定两端始终使用同一组基。此时若换基，输入端从新基换回旧基，输出端从旧基换到新基，两端的换基矩阵互为逆。

**定义 3.5（相似）**　若两个同阶实方阵 $A,A'$ 满足 $A'=P^{-1}AP$，其中 $P$ 是同阶可逆实矩阵，则称 $A$ 与 $A'$ 相似。

**命题 3.6（相似与端同态换基）**　设 $V$ 是有限维实向量空间，$T:V\to V$ 线性，$\mathcal B,\mathcal B'$ 是 $V$ 的有序基。令 $A=[T]_{\mathcal B\leftarrow\mathcal B}$，$P=P_{\mathcal B\leftarrow\mathcal B'}$，则
$$
[T]_{\mathcal B'\leftarrow\mathcal B'}=P^{-1}AP.
$$
反过来，任何与 $A$ 相似的矩阵，都能用 $V$ 的某一组有序基同时作为输入基和输出基，从 $T$ 得到。

**证明。** 在命题 3.5 中令旧输出基等于 $\mathcal B$、新输出基等于 $\mathcal B'$，左侧的换基因子就是 $P_{\mathcal B'\leftarrow\mathcal B}=P^{-1}$。反过来，若给定 $A'=P^{-1}AP$，就把 $P$ 的各列作为一组新向量在 $\mathcal B$ 下的坐标。对每个 $v\in V$，方程 $Px=[v]_{\mathcal B}$ 有唯一解 $x$，即 $v$ 在这组新向量下有唯一展开，所以这些向量构成有序基 $\mathcal B'$。按构造 $P=P_{\mathcal B\leftarrow\mathcal B'}$，故 $A'$ 就是 $T$ 在该基下的矩阵。

**例题 3.3（翻折的两张坐标表）**　回到 $R(x,y)=(x,-y)$。求它在标准基 $\mathcal E$ 和斜基 $\mathcal F=((1,1),(1,-1))$ 下的矩阵，每次输入和输出都用同一组基。

**解。** 对 $(x,y)=a(1,1)+b(1,-1)$，唯一解是 $a=(x+y)/2$、$b=(x-y)/2$，所以 $\mathcal F$ 是基。标准基下的矩阵是 $A=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$。从 $\mathcal F$ 到 $\mathcal E$ 的换基矩阵是 $P=\begin{pmatrix}1&1\\1&-1\end{pmatrix}$，由 $P^2=2I_2$ 得 $P^{-1}=\tfrac12P$。因此
$$
[R]_{\mathcal F\leftarrow\mathcal F}
=P^{-1}AP
=\frac12\begin{pmatrix}1&1\\1&-1\end{pmatrix}
\begin{pmatrix}1&1\\-1&1\end{pmatrix}
=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
这也与直接观察相符：两支斜基向量被交换。例如 $(3,1)$ 的斜基坐标为 $(2,1)^{\mathsf T}$，交换后得到 $(1,2)^{\mathsf T}$，还原为 $(3,-1)$；用标准坐标算则是把第二项变号。

最后，不能把「同一映射的两个矩阵」无条件地说成相似。以平面的恒等映射为例，两端都用 $\mathcal E$ 时矩阵是 $I_2$；输入用 $\mathcal E$、输出用 $\mathcal F$ 时，矩阵却是上例的 $P^{-1}\ne I_2$。任何可逆矩阵 $D$ 都满足 $D^{-1}I_2D=I_2$，所以这两个矩阵不相似。区别就在于第二种记法只换了输出基。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1**　设 $v_1=(1,1)$、$v_2=(1,2)$。要求线性映射 $T:\mathbb R^2\to\mathbb R^2$ 满足 $T(v_1)=(2,0)$、$T(v_2)=(1,1)$。说明这样的映射恰有一个，求 $T(x,y)$ 及它在标准基下的矩阵。能否在不更改前两项要求的情况下，再指定 $T(2,3)=(3,0)$？

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2**　设 $\mathcal E=(e_1,e_2)$ 是 $\mathbb R^2$ 的标准基，$\mathcal F=(e_1+e_2,e_2)$。两个线性映射 $T,S:\mathbb R^2\to\mathbb R^2$ 满足
$$
[T]_{\mathcal F\leftarrow\mathcal E}=\begin{pmatrix}1&1\\0&1\end{pmatrix},
\qquad
[S]_{\mathcal E\leftarrow\mathcal E}=\begin{pmatrix}2&0\\0&1\end{pmatrix}.
$$
求 $S\circ T$ 在标准基下的矩阵，判断它是否可逆；若可逆，求逆映射在标准基下的矩阵。为什么不能直接用所给的两个矩阵表示这次合成？

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3**　设 $T:\mathbb R^2\to\mathbb R^3$ 为 $T(x,y)=(x+y,x-y,y)$。输入基取 $\mathcal B=((1,1),(1,0))$，输出基取 $\mathcal C=((1,0,0),(1,1,0),(0,1,1))$。分别写出从 $\mathcal B$ 到二维标准基、从三维标准基到 $\mathcal C$ 的换基矩阵，据此求 $[T]_{\mathcal C\leftarrow\mathcal B}$。用 $v=(2,1)$ 核对结果。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4**　设 $T:V\to W$ 是有限维实向量空间之间的线性映射。证明：存在线性映射 $S:W\to V$ 满足 $S\circ T=\operatorname{id}_V$，当且仅当 $T$ 单射。在已有 $S\circ T=\operatorname{id}_V$ 的情况下，再有 $T\circ S=\operatorname{id}_W$ 的充要条件是什么？可用：有限维空间中的线性无关组可以扩充为一组基，空组也可以。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5**　设 $T:\mathbb R^2\to\mathbb R^2$ 为 $T(x,y)=(x+y,0)$。找一组有序基，使 $T$ 在输入、输出都用这组基时的矩阵为 $\begin{pmatrix}1&0\\0&0\end{pmatrix}$。证明没有一组基能在两端同时使用时得到矩阵 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$。若允许输入和输出分别选基，能否得到 $N$？

</div>

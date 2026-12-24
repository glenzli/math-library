# 第五十五章　商空间与三个同构定理：忽略一个子空间后剩下什么

在第五十四章研究对偶时，我们曾将一个子空间内部的自由方向忽略，得到商空间上的线性泛函。本章从头建立商空间的向量结构，证明商映射与线性映射下降的唯一性，再给出三个基本同构定理。它们分别刻画一个映射的核、两个子空间的和与交、以及先后两次取商的关系。重点不只是计算维数，而是在每个情形下写出自然同构并证明它与代表元的选择无关。

## 55.1 从陪集构造向量空间

固定有限维 $\mathbb F$-向量空间 $V$，底域取实数或复数，$U\subseteq V$ 为线性子空间。对 $v\in V$，记陪集
$$
v+U=\{v+u:u\in U\}.
$$
两个向量给出相同陪集，当且仅当其差属于 $U$。确实，若 $v+U=w+U$，则 $v\in w+U$，故 $v-w\in U$；反过来若 $v-w\in U$，则平移该差没有改变子空间 $U$，所以陪集相等。因此陪集可以被视为将差在 $U$ 中的所有向量识别后得到的对象。

定义商空间的底集及其加法、数乘为
$$
V/U=\{v+U:v\in V\},\qquad
(v+U)+(w+U)=(v+w)+U,\qquad
a(v+U)=av+U.
$$
这些定义与代表元无关：若 $v-v'\in U,w-w'\in U$，则 $(v+w)-(v'+w')\in U$；对任意 $a\in\mathbb F$，也有 $av-av'\in U$。因此两个运算在陪集上良好定义。向量空间公理由 $V$ 中的相应公理经过陪集映射继承，零元为 $0+U=U$，负元为 $(-v)+U$。

自然商映射
$$
q:V\to V/U,\qquad q(v)=v+U
$$
为线性满射，且 $\ker q=U$。这里 $U$ 不再被表示为许多个不同向量，而是在商空间中共同成为零向量。

**命题 55.1（商空间的维数）。** 若 $\dim V=n,\dim U=r$，则 $\dim(V/U)=n-r$。若 $V=U\oplus W$，则 $q|_W:W\to V/U$ 为同构。

**证明。** 先选 $U$ 的一组基 $u_1,\ldots,u_r$，再延拓成 $V$ 的基
$$
u_1,\ldots,u_r,w_1,\ldots,w_{n-r}.
$$
相应陪集 $w_1+U,\ldots,w_{n-r}+U$ 生成整个商空间：任意 $v$ 在原基中展开，前 $r$ 个分量取商后都变成零。若线性组合 $\sum_j c_j(w_j+U)=U$，则 $\sum_j c_jw_j\in U$。由于原列整体为基，比较 $w_j$ 的坐标得所有 $c_j=0$，所以这组陪集线性独立，确为一组商空间的基。

若已有补空间 $W$，则每个 $v=u+w$，其中 $u\in U,w\in W$，陪集 $v+U=w+U$，所以 $q|_W$ 满射；若 $q(w)=0$，则 $w\in U\cap W=\{0\}$，故单射。$\square$

商空间的定义不依赖于补空间的选择；选择补空间只是让每个陪集有一个方便的代表元。这个区别与第五十一章中由不同补空间决定不同斜投影的现象一致。

## 55.2 线性映射什么时候能下降到商

**定理 55.2（商映射的泛性质）。** 给定线性映射 $T:V\to Z$。存在唯一线性映射 $\bar T:V/U\to Z$ 使
$$
T=\bar T\circ q
$$
当且仅当 $U\subseteq\ker T$。

**证明。** 若有这样的 $\bar T$，对任意 $u\in U$，$T(u)=\bar T(q(u))=\bar T(0)=0$，必有 $U\subseteq\ker T$。反过来若此包含成立，定义
$$
\bar T(v+U)=T(v).
$$
若 $v+U=w+U$，则 $v-w\in U\subseteq\ker T$，故 $T(v)=T(w)$，良好定义。由 $T$ 的线性性及商空间运算定义，$\bar T$ 线性。对任意 $v$，有 $\bar T(q(v))=T(v)$，满足分解。又因 $q$ 满射，每个商空间元素都形如 $q(v)$，故这条分解式已唯一决定 $\bar T$。$\square$

这条性质也可有效判断由矩阵诱导商空间映射的合法性：只需检验欲消去的子空间是否包含在原映射的核中，而不需要为每个陪集选择特定的代表元。

**定理 55.3（第一同构定理）。** 对任意线性映射 $T:V\to Z$，有自然同构
$$
V/\ker T\longrightarrow\operatorname{ran}T,\qquad
v+\ker T\longmapsto T(v).
$$

**证明。** 先把 $T$ 的目标缩小为 $\operatorname{ran}T$，由定理 55.2 可下降到 $V/\ker T$，所得映射良好定义且线性。显然它满射到 $\operatorname{ran}T$。若陪集 $v+\ker T$ 被送到零，则 $T(v)=0$，即 $v\in\ker T$，原陪集就是商空间的零元，所以映射单射。$\square$

例如对 $T:\mathbb R^3\to\mathbb R^2$、$T(x,y,z)=(x-z,y+z)$，核是 $\operatorname{span}((1,-1,1)^\mathsf T)$，且 $T$ 对任意输出 $(a,b)$ 可取输入 $(a,b,0)$，所以满射。第一同构定理给
$$
\mathbb R^3/\operatorname{span}((1,-1,1)^\mathsf T)\cong\mathbb R^2.
$$
同构送 $(x,y,z)+\ker T$ 到 $(x-z,y+z)$，因此两个保留坐标明确描述了忽略核方向后剩下的信息。

## 55.3 第二同构定理：和与交决定增加了哪些方向

给定同一空间 $V$ 中的两个子空间 $U,W$。它们的和 $U+W=\{u+w:u\in U,w\in W\}$ 为子空间，且 $W$ 是 $U+W$ 的子空间；交 $U\cap W$ 则为 $U$ 的子空间。

**定理 55.4（第二同构定理）。** 映射
$$
U/(U\cap W)\longrightarrow (U+W)/W,\qquad
u+(U\cap W)\longmapsto u+W
$$
为线性同构。

**证明。** 定义线性映射 $L:U\to(U+W)/W,\ L(u)=u+W$。凡 $(U+W)/W$ 中的元素均形如 $(u+w)+W=u+W$，所以 $L$ 满射。又 $L(u)=W$ 当且仅当 $u\in W$；由于定义域是 $U$，其核恰为 $U\cap W$。现在应用第一同构定理，得到带有上述显式公式的同构。$\square$

对两边取维数并使用命题 55.1，立即得到 熟悉的维数等式
$$
\dim U-\dim(U\cap W)=\dim(U+W)-\dim W.
$$
移项就是 $\dim(U+W)=\dim U+\dim W-\dim(U\cap W)$。不过同构定理比单纯的维数相等更强，它还指出两边空间中的每个元素究竟怎样对应。

例如在 $\mathbb R^3$ 取 $U=\operatorname{span}(e_1,e_2)$、$W=\operatorname{span}(e_2,e_3)$。和为全空间，交为 $\operatorname{span}(e_2)$。第二同构定理说明 $U/\operatorname{span}(e_2)$ 自然同构到 $\mathbb R^3/W$：在两个商空间中都只保留第一坐标。共同方向 $e_2$ 必须在左侧被消去；已经属于 $W$ 的方向本来就不会在右侧贡献新维数。

## 55.4 第三同构定理：逐次取商与一次取商

固定嵌套子空间 $U\subseteq W\subseteq V$。令 $W/U=\{w+U:w\in W\}$，视为 $V/U$ 的子空间。这里的嵌套条件保证先消去的方向确实都位于随后欲消去的子空间中。

**定理 55.5（第三同构定理）。** 有自然同构
$$
(V/U)/(W/U)\longrightarrow V/W,\qquad
(v+U)+(W/U)\longmapsto v+W.
$$

**证明。** 定义 $L:V/U\to V/W$ 为 $L(v+U)=v+W$。若 $v+U=v'+U$，则 $v-v'\in U\subseteq W$，故 $v+W=v'+W$，良好定义；其线性性直接由陪集运算得到。显然 $L$ 满射，因为每个 $v+W$ 都有原像 $v+U$。又 $L(v+U)=W$ 等价于 $v\in W$，因此 $\ker L=W/U$。第一同构定理给出所述映射。$\square$

这个结论说明先删去 $U$ 的方向，再从剩余空间删去 $W/U$，与在原空间中直接删去 $W$ 完全一致。若嵌套不成立，$W/U$ 作为这个子空间的写法就没有意义；在那种情形中可以考虑 $U+W$ 后再取商，但须另行明确。

还有一个与不变子空间有关的常用应用。

**命题 55.6（不变子空间上的诱导算子）。** 对线性算子 $T:V\to V$，存在唯一线性算子 $\widetilde T:V/U\to V/U$，使 $\widetilde T q=qT$，当且仅当 $T(U)\subseteq U$。此时 $\widetilde T(v+U)=T(v)+U$。

**证明。** 对复合映射 $qT:V\to V/U$ 应用定理 55.2。其在 $U$ 上为零等价于对每个 $u\in U$，$q(Tu)=0$，即 $Tu\in U$。因此下降存在的充要条件正是不变性，且公式与唯一性由泛性质直接得到。$\square$

这说明在不变子空间上能够轮流研究限制算子 $T|_U$ 与商算子 $\widetilde T$。取一组先含 $U$ 的基再延拓的坐标，$T$ 的矩阵呈现为上块三角形式；左上块描述限制算子，右下块描述商算子。右上块还记录从补空间到 $U$ 的作用，因此单凭限制和商未必能完全恢复原算子。

## 习题

<div data-mb-exercise="ch55-ex01">

**55.1** 在 $\mathbb R^3$ 中取 $U=\operatorname{span}((1,1,1)^\mathsf T)$。证明 $e_1+U,e_2+U$ 构成商空间的一组基，写出任意 $(x,y,z)^\mathsf T+U$ 在此基下的坐标。

</div>

<div data-mb-exercise="ch55-ex02">

**55.2** 给 $T:\mathbb R^3\to\mathbb R^2,\ T(x,y,z)=(x+y,y+z)$。求它的核与像，写出第一同构定理的显式对应，并判断它能否沿 $\operatorname{span}((1,1,1)^\mathsf T)$ 的商下降。

</div>

<div data-mb-exercise="ch55-ex03">

**55.3** 在 $\mathbb R^4$ 中取 $U=\operatorname{span}(e_1,e_2,e_3)$，$W=\operatorname{span}(e_2,e_3,e_4)$。计算和与交，再写出第二同构定理两侧商空间的一组对应基。

</div>

<div data-mb-exercise="ch55-ex04">

**55.4** 在 $\mathbb R^3$ 中令 $U=\operatorname{span}(e_1)$、$W=\operatorname{span}(e_1,e_2)$。先算 $\mathbb R^3/U$ 的基，再算 $(\mathbb R^3/U)/(W/U)$ 的基，验证第三同构定理保留的是相同的第三坐标。

</div>

<div data-mb-exercise="ch55-ex05">

**55.5** 给出 $T=\begin{pmatrix}2&1&4\\0&3&5\\0&0&6\end{pmatrix}$ 与 $U=\operatorname{span}(e_1,e_2)$。证明 $U$ 不变，求限制算子及商算子的矩阵，并指出被这两个矩阵忽略了原矩阵的哪些条目。

</div>

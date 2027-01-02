# 第五十五章　商空间与三个同构定理：忽略一个子空间后剩下什么

第五十四章通过商映射刻画了在指定子空间上为零的线性泛函。本章构造商空间的向量空间结构，证明商映射的泛性质，再给出三个基本同构定理。它们分别刻画一个映射的核、两个子空间的和与交、以及先后两次取商的关系。除了维数公式，本章给出各自然同构的显式表达，并验证其与代表元的选择无关。

## 55.1 从陪集构造向量空间

固定有限维 $\mathbb F$-向量空间 $V$，底域取实数或复数，$U\subseteq V$ 为线性子空间。对 $v\in V$，记陪集
$$
v+U=\{v+u:u\in U\}.
$$
两个向量所确定的陪集相等，当且仅当其差属于 $U$。若 $v+U=w+U$，则 $v\in w+U$，故 $v-w\in U$；反过来若 $v-w\in U$，则以该差平移不改变子空间 $U$，所以陪集相等。因此商空间中的等价关系由向量之差是否属于 $U$ 确定。

定义商空间的底集及其加法、数乘为
$$
V/U=\{v+U:v\in V\},\qquad
(v+U)+(w+U)=(v+w)+U,\qquad
a(v+U)=av+U.
$$
这些运算与代表元的选择无关：若 $v-v'\in U,w-w'\in U$，则 $(v+w)-(v'+w')\in U$；对任意 $a\in\mathbb F$，也有 $av-av'\in U$。因此两个运算在陪集上良定义。向量空间公理由 $V$ 中的相应公理经陪集运算继承，零元为 $0+U=U$，加法逆元为 $(-v)+U$。

自然商映射
$$
q:V\to V/U,\qquad q(v)=v+U
$$
为线性满射，且 $\ker q=U$。$U$ 中的所有向量均映为商空间的零元。

**命题 55.1（商空间的维数）。** 若 $\dim V=n,\dim U=r$，则 $\dim(V/U)=n-r$。若 $V=U\oplus W$，则 $q|_W:W\to V/U$ 为同构。

**证明。** 先选 $U$ 的一组基 $u_1,\ldots,u_r$，再延拓成 $V$ 的基
$$
u_1,\ldots,u_r,w_1,\ldots,w_{n-r}.
$$
对应的陪集 $w_1+U,\ldots,w_{n-r}+U$ 生成整个商空间：任意 $v$ 在原基中展开，前 $r$ 个基向量的线性组合映为零元。若线性组合 $\sum_j c_j(w_j+U)=U$，则 $\sum_j c_jw_j\in U$。由原基的线性无关性，比较 $w_j$ 对应的系数，得到所有 $c_j=0$，所以这组陪集线性独立，构成商空间的一组基。

若已知补空间 $W$，则每个 $v=u+w$，其中 $u\in U,w\in W$，陪集 $v+U=w+U$，所以 $q|_W$ 满射；若 $q(w)=0$，则 $w\in U\cap W=\{0\}$，故单射。$\square$

商空间的定义不依赖于补空间的选择；给定补空间可唯一确定各陪集在其中的代表元。这与第五十一章中由不同补空间决定不同斜投影的构造相对应。

## 55.2 线性映射什么时候能下降到商

**定理 55.2（商映射的泛性质）。** 给定线性映射 $T:V\to Z$。存在唯一线性映射 $\bar T:V/U\to Z$ 使
$$
T=\bar T\circ q
$$
当且仅当 $U\subseteq\ker T$。

**证明。** 若有这样的 $\bar T$，对任意 $u\in U$，$T(u)=\bar T(q(u))=\bar T(0)=0$，必有 $U\subseteq\ker T$。反之，若该包含关系成立，定义
$$
\bar T(v+U)=T(v).
$$
若 $v+U=w+U$，则 $v-w\in U\subseteq\ker T$，故 $T(v)=T(w)$，良定义。由 $T$ 的线性性及商空间运算定义，$\bar T$ 线性。对任意 $v$，有 $\bar T(q(v))=T(v)$，满足分解。又因 $q$ 满射，每个商空间元素都形如 $q(v)$，故分解式唯一确定 $\bar T$。$\square$

该泛性质给出映射 $T:V\to Z$ 经商映射分解且目标空间仍为 $Z$ 的判据：检验 $U\subseteq\ker T$ 即可，无须选择代表元。若目标也取商，例如对 $Z$ 的子空间 $L$ 考虑 $V/U\to Z/L$，则应对复合映射 $q_L\circ T$ 应用该定理。其充要条件为 $T(U)\subseteq L$，而不必有 $U\subseteq\ker T$。

**定理 55.3（第一同构定理）。** 对任意线性映射 $T:V\to Z$，有自然同构
$$
V/\ker T\longrightarrow\operatorname{ran}T,\qquad
v+\ker T\longmapsto T(v).
$$

**证明。** 先将 $T$ 的目标空间限制为 $\operatorname{ran}T$，由定理 55.2 可下降到 $V/\ker T$，所得映射良定义且线性，并满射至 $\operatorname{ran}T$。若陪集 $v+\ker T$ 映为零，则 $T(v)=0$，即 $v\in\ker T$，原陪集就是商空间的零元，所以映射单射。$\square$

例如对 $T:\mathbb R^3\to\mathbb R^2$、$T(x,y,z)=(x-z,y+z)$，核是 $\operatorname{span}((1,-1,1)^\mathsf T)$，且 $T$ 对任意输出 $(a,b)$ 可取输入 $(a,b,0)$，所以满射。由第一同构定理可得
$$
\mathbb R^3/\operatorname{span}((1,-1,1)^\mathsf T)\cong\mathbb R^2.
$$
该同构将 $(x,y,z)+\ker T$ 映至 $(x-z,y+z)$，从而给出商空间的坐标表示。

## 55.3 第二同构定理：和与交决定增加了哪些方向

给定同一空间 $V$ 中的两个子空间 $U,W$。它们的和 $U+W=\{u+w:u\in U,w\in W\}$ 为子空间，且 $W$ 是 $U+W$ 的子空间；交 $U\cap W$ 则为 $U$ 的子空间。

**定理 55.4（第二同构定理）。** 映射
$$
U/(U\cap W)\longrightarrow (U+W)/W,\qquad
u+(U\cap W)\longmapsto u+W
$$
为线性同构。

**证明。** 定义线性映射 $L:U\to(U+W)/W,\ L(u)=u+W$。任意 $(U+W)/W$ 中的元素均形如 $(u+w)+W=u+W$，所以 $L$ 满射。又 $L(u)=W$ 当且仅当 $u\in W$；由于定义域是 $U$，其核恰为 $U\cap W$。应用第一同构定理，得到带有上述显式公式的同构。$\square$

对两边取维数并使用命题 55.1，得到维数等式
$$
\dim U-\dim(U\cap W)=\dim(U+W)-\dim W.
$$
移项得 $\dim(U+W)=\dim U+\dim W-\dim(U\cap W)$。该同构不仅给出维数等式，而且确定两个商空间元素之间的对应。

例如在 $\mathbb R^3$ 取 $U=\operatorname{span}(e_1,e_2)$、$W=\operatorname{span}(e_2,e_3)$。和为全空间，交为 $\operatorname{span}(e_2)$。第二同构定理说明 $U/\operatorname{span}(e_2)$ 与 $\mathbb R^3/W$ 自然同构，两者均以第一坐标刻画。公共方向 $e_2$ 在左侧的商映射下为零；属于 $W$ 的方向在右侧商映射下也为零。

## 55.4 第三同构定理：逐次取商与一次取商

固定嵌套子空间 $U\subseteq W\subseteq V$。令 $W/U=\{w+U:w\in W\}$，视为 $V/U$ 的子空间。嵌套条件保证上述商子空间的定义成立。

**定理 55.5（第三同构定理）。** 有自然同构
$$
(V/U)/(W/U)\longrightarrow V/W,\qquad
(v+U)+(W/U)\longmapsto v+W.
$$

**证明。** 定义 $L:V/U\to V/W$ 为 $L(v+U)=v+W$。若 $v+U=v'+U$，则 $v-v'\in U\subseteq W$，故 $v+W=v'+W$，良定义；其线性性直接由陪集运算得到。映射 $L$ 满射，因为每个 $v+W$ 都有原像 $v+U$。又 $L(v+U)=W$ 等价于 $v\in W$，因此 $\ker L=W/U$。由第一同构定理得到所述映射。$\square$

该同构表明先对 $U$ 取商，再对 $W/U$ 取商，与直接对 $W$ 取商自然等价。若嵌套不成立，则 $W/U$ 不是按商空间定义可取的子空间；此时 $W$ 在商映射 $q:V\to V/U$ 下的像为 $(U+W)/U$。事实上，$w+U=(u+w)+U$ 对任意 $u\in U$ 成立。第三同构定理应用于 $U\subseteq U+W\subseteq V$，此时 $(V/U)/((U+W)/U)\cong V/(U+W)$。

商映射的泛性质也适用于不变子空间。

**命题 55.6（不变子空间上的诱导算子）。** 对线性算子 $T:V\to V$，存在唯一线性算子 $\widetilde T:V/U\to V/U$，使 $\widetilde T q=qT$，当且仅当 $T(U)\subseteq U$。此时 $\widetilde T(v+U)=T(v)+U$。

**证明。** 对复合映射 $qT:V\to V/U$ 应用定理 55.2。其在 $U$ 上为零等价于对每个 $u\in U$，$q(Tu)=0$，即 $Tu\in U$。因此下降存在的充要条件正是不变性，且公式与唯一性由泛性质直接得到。$\square$

对于不变子空间可分别研究限制算子 $T|_U$ 与商算子 $\widetilde T$。取由 $U$ 的基延拓所得的基，$T$ 的矩阵为上块三角形式；左上块描述限制算子，右下块描述商算子。右上块表示补空间映射至 $U$ 的分量，因此仅由限制算子和商算子通常不能确定原算子。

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

**55.4** 在 $\mathbb R^3$ 中令 $U=\operatorname{span}(e_1)$、$W=\operatorname{span}(e_1,e_2)$。先求 $\mathbb R^3/U$ 的基，再求 $(\mathbb R^3/U)/(W/U)$ 的基，验证第三同构定理在两商空间中的第三坐标相同。

</div>

<div data-mb-exercise="ch55-ex05">

**55.5** 给出 $T=\begin{pmatrix}2&1&4\\0&3&5\\0&0&6\end{pmatrix}$ 与 $U=\operatorname{span}(e_1,e_2)$。证明 $U$ 不变，求限制算子及商算子的矩阵，并指出原矩阵中未由这两个矩阵确定的条目。

</div>

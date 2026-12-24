# 第三十六章　沿结所围的曲面切开，为什么同调由一个 Laurent 矩阵记下

给一条三维空间中的结找一张以它为边界的定向曲面，再将曲面向两侧各推开一点。某条闭路相对于原曲面另一条闭路的链接数，可能因向哪一侧推动而不同；二者的差恰是曲面上的交数。保留这两份链接矩阵之后，沿曲面切开结外部、逐层重新粘出无限循环覆盖，就能把每次粘合写成同一个矩阵，只是在一侧额外记一次跨层。这就是 Alexander 多项式中变量出现的几何来源。

## 36.1 同一张曲面的两侧，用同一组链接坐标

取定向结 $K\subset S^3$ 和一张连通定向 Seifert 曲面 $F$（即 $\partial F=K$），其亏格为 $g$。令 $c_1,\ldots,c_{2g}$ 为 $H_1(F;\mathbb Z)$ 的整数基，以曲面定向和环境定向确定正法向。用 $c_j^+,c_j^-$ 标记该闭路向正、负法向的微小推离；若闭路用一般循环代表，以下按线性延拓理解。设
$$
V_{ij}=\operatorname{lk}(c_i,c_j^+).
$$
链接数取定向闭路与另一闭路张成二链的交数，交换两条闭路不改变链接数。负侧的链接矩阵是 $V^{\mathsf T}$：可在曲面的积邻域里把一条正侧推离的曲线与原曲线整体向负法向平移，得到 $\operatorname{lk}(c_j,c_i^+)=\operatorname{lk}(c_i,c_j^-)$。

两侧之差是曲面交数。取连接 $c_j^-$ 与 $c_j^+$ 的环带，其定向先列正法向、再列 $c_j$ 切向，所得边界是 $c_j^+-c_j^-$。在其与 $c_i$ 的交点，环境交数所用方向为 $(c_i,\nu,c_j)$，交换后两个位置才成为 $(c_i,c_j,\nu)$。后者的符号就是曲面交数 $c_i\cdot c_j$，故在这里的约定下
$$
V_{ij}-V_{ji}=-c_i\cdot c_j.
\tag{36.1}
$$
特别是在辛基中，$V-V^{\mathsf T}$ 是标准交数矩阵的负号，行列式为一；任何整数基变换的行列式为 $\pm1$，故其行列式仍为一。这解释了为何不是任意整数方阵都可能直接充当 Seifert 矩阵。

取 $F$ 的闭正则邻域（两侧和边缘均带厚度），令 $Y$ 为其外部。由 Alexander 对偶，$Y$ 连通且 $H_1(Y;\mathbb Z)\cong H^1(F;\mathbb Z)\cong\mathbb Z^{2g}$。这里使用标准的对偶定理：补集同调由对 $F$ 上循环的链接评价读出；去掉正则邻域而不是只去掉 $F$，不会改变补集的同伦型（可沿邻域的外向领圈退回）。具体以 $\operatorname{lk}(c_i,\gamma)$ 作为 $H_1(Y)$ 的第 $i$ 个坐标。两侧包含映射 $i_+,i_-:H_1(F)\to H_1(Y)$ 在这些坐标中恰为 $V,V^{\mathsf T}$，即使 $Y$ 本身并非一个把手体，也不影响这份同调账。

## 36.2 一次跨层为什么要乘上变量 $t$

令 $X=S^3\setminus\operatorname{int}N(K)$ 为结外部。在其中沿缩入外部的 Seifert 曲面切开，可得到上述 $Y$ 的同伦模型，曲面边缘的环带只对应原外部边界上的领圈。将同样的切开块按整数 $j$ 排成一列，把相邻两侧依次粘合：这就得到与绕结整数链接数对应的无限循环覆盖 $\widetilde X$。基本原理是路径每有一次带符号穿越 Seifert 曲面，便换到下一层；到曲面取交数正是绕结的整数链接数。选择 deck 生成元 $t$ 使第 $j$ 块负侧与第 $j+1$ 块正侧匹配。令 $\Lambda=\mathbb Z[t,t^{-1}]$。

对这列粘合块使用 Mayer–Vietoris，同调的相关部分是
$$
\begin{aligned}
H_1(F)\otimes\Lambda &\xrightarrow{\,t i_+-i_-\,}
H_1(Y)\otimes\Lambda \longrightarrow H_1(\widetilde X;\mathbb Z)\\
&\longrightarrow H_0(F)\otimes\Lambda
\xrightarrow{t-1} H_0(Y)\otimes\Lambda .
\end{aligned}
$$
这一写法可先对有限相邻块使用带重叠领圈的序列，并对增加的块取直极限；链与循环只有有限支撑，所以在同调中不会额外添一份无穷远的生成元。重叠领圈各退到一份 $F$，块各退到 $Y$；对界面写两侧包含的差时，正侧所在块的指标比负侧大一，故乘上 $t$。由于 $F,Y$ 都连通，最后一箭头是在 $\Lambda$ 上乘 $t-1$，它是单射。于是
$$
H_1(\widetilde X;\mathbb Z)\cong
\operatorname{coker}_{\Lambda}(tV-V^{\mathsf T}).
\tag{36.2}
$$
这里的同调是带 deck 作用的 $\Lambda$ 模，而不是仅仅把矩阵当成实矩阵并取若干个数值特征根。其呈示矩阵由两份包含在同一链接坐标中的记录组成。

## 36.3 从矩阵取行列式，有什么是不随选择而变的

定义
$$
\Delta(t)=\det(tV-V^{\mathsf T}).
$$
按照 (36.2)，它生成该模的第零 Fitting 理想（定义为呈示矩阵的最大满行阶子式生成的理想）。这个理想与呈示无关：基本行列变换不改子式生成的理想；增删由旧关系推出的冗余关系不改它；添一个生成元及其定义关系时，新矩阵添出一个单位主项，按其行列展开又得到相同理想。这些呈示变换连接同一有限呈示模的不同呈示。因此 $\Delta$ 是由覆盖同调决定的 Alexander 多项式代表，允许乘 $\Lambda$ 的单位 $\pm t^j$。将 deck 方向反过来则把 $t$ 换成 $t^{-1}$。

由 (36.1)，$\Delta(1)=1$，故该行列式不恒为零，矩阵在 $\mathbb Q(t)$ 上可逆。又因为矩阵阶数 $2g$ 为偶数，转置后直接得到
$$
t^{2g}\Delta(t^{-1})
=\det(V-tV^{\mathsf T})=\det(tV-V^{\mathsf T})
=\Delta(t).
\tag{36.3}
$$
在 $t=-1$ 处，整矩阵 $-V-V^{\mathsf T}$ 模二后等于在 $t=1$ 时的矩阵，所以 $\Delta(-1)$ 是奇数。这件事在下一章有直接拓扑意义：双分支覆盖的一阶同调一定是有限奇数阶群，而不是某个可能含自由方向的矩阵核。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 若所取 Seifert 曲面为盘，写出 (36.2) 与 Alexander 多项式。为什么应约定空方阵行列式为一，而不是零？

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 将曲面基按整数可逆矩阵 $P$ 改换（新基坐标列组成 $P$）。写出新旧 Seifert 矩阵之间的关系，并验证行列式代表 $\Delta$ 在这一步不变。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 给定一个 Seifert 矩阵 $V=\begin{pmatrix}1&0\\1&1\end{pmatrix}$。求 $V-V^{\mathsf T}$、$\Delta(t)$、$\Delta(1)$、$\Delta(-1)$，再直接核对 (36.3)。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 对矩阵 $V=\begin{pmatrix}a&b\\b+1&c\end{pmatrix}$，证明
$\Delta(t)=t+(ac-b(b+1))(t-1)^2$。
从这个公式重新读出 $\Delta(-1)$ 的奇偶性。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 若某个亏格一的 Seifert 曲面有矩阵 $\begin{pmatrix}0&0\\1&0\end{pmatrix}$，算出其多项式代表，并说明为什么 Alexander 多项式的广义次数不能简单等同于所选曲面一阶同调的秩。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)

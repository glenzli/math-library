# #h-70ee2b0ad38f475c Lipschitz 曲线的分片与例外像

引理 #h-ee0ed4ccd66186d8（零速度不产生长度；非零速度可拆成双 Lipschitz 块）：不可微点和导数为零的点的像，合在一起是 $\mathcal H^1$ 零测集。其余参数点可分成可数个不交 Borel 集 $B_i$，使 $\gamma|_{B_i}$ 为双 Lipschitz，即存在 $0<c_i\le C_i$ 使
$$
c_i|s-t|\le|\gamma(s)-\gamma(t)|\le C_i|s-t|\qquad(s,t\in B_i).
\tag{10.1}
$$

**证明。** 不可微参数集合 Lebesgue 零测，像由命题 3.2 仍为 $\mathcal H^1$ 零测。记导数为零的点集为 $Z$。给定任意 $\varepsilon>0$，每个 $s\in Z$ 都有某个整数 $k>0$ 使
$$
|\gamma(t)-\gamma(s)|\le\varepsilon|t-s|
\qquad (t\in I,\ |t-s|<1/k).
$$
按可用的 $k$ 和长度严格小于 $1/k$ 的网格区间，列出一批覆盖 $Z$ 的 Borel 集（如前，只用有理比较端点即能检验）。按列出次序扣去已经出现过的部分，得到不交小块 $Z_j$；任意两点在同块时，上式成立。因此
$$
\mathcal H^1(\gamma(Z))
\le\sum_j\mathcal H^1(\gamma(Z_j))
\le\varepsilon\sum_j|Z_j|
\le\varepsilon(b-a),
$$
其中 $|Z_j|$ 为 Lebesgue 测度。不要求这些像不交，因为这里只用上界。令 $\varepsilon$ 趋零。

对 $\gamma'(s)\ne0$ 的点，取一个非零有理向量 $u$，使 $|\gamma'(s)-u|<|u|/6$，再用可微性选 $k$，使得
$$
|\gamma(t)-\gamma(s)-u(t-s)|\le\frac{|u|}{3}|t-s|
\qquad(t\in I,\ |t-s|<1/k).
\tag{10.2}
$$
对所有有理 $u$、整数 $k$ 和相应的小网格区间列出可用块，仍是可数 Borel 覆盖；同样扣去先前部分后得到 $B_i$。同块内两点用 (10.2) 就有距离界 $(2|u|/3)|t-s|$ 与 $(4|u|/3)|t-s|$。所以每块都双 Lipschitz。

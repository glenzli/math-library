# 第十一章　放开三个角，会多出多少低频

把三个外角固定在零的垫片没有零频；把三个角改成不流出，常温就是一个永久保留的模式。再往上，频率真的会完全乱掉吗？不会：同一个能量，只是从试探空间移走三条顶点约束，任意阈值以下能多出来的频率至多三个。证明这个结论不需要列出垫片的精确谱，只要先处理常数核，再用几何上很直接的维数比较。

## 11.1 零通量要求源的总和为零

取 [第八章](08_compact_green_operator_and_dirichlet_spectrum.md)的均匀概率测度 $\mu$，记 $H=L^2(K,\mu;\mathbb R)$、$\mu u=\int_Ku\,d\mu$，$H_\circ=\{u\in H:\mu u=0\}$。在能量空间 $\mathcal F$ 中也记 $\mathcal F_\circ=\{u\in\mathcal F:\mu u=0\}$。用 $D_R=\sup_{x,y\in K}R(x,y)$ 表示电阻直径；[第六章](06_resistance_metric_and_energy_space.md)给出的电阻界说明 $0<D_R<\infty$。对 $u\in\mathcal F_\circ$，
$$
|u(x)|=\left|\int (u(x)-u(y))\,d\mu(y)\right|
\le \sqrt{D_R E(u)}.
$$
此外 $\mathcal F_\circ$ 在 $\sqrt{E}$ 下完备：从第六章在 $p_0$ 处锚定的空间映到这里，只需减去均值；反向是减去 $p_0$ 处的值，两步保持能量。

**定理 11.1（指定通量问题的兼容条件）。** 设有限有符号测度 $\nu$ 不给 $V_0$ 质量，$c_i\in\mathbb R$ 为外角通量。方程
$$
E(u,v)=\int_K v\,d\nu+\sum_{i=0}^2c_i v(p_i)\qquad(v\in\mathcal F)
$$
有解当且仅当 $\nu(K)+\sum_i c_i=0$。条件满足后，恰有一个均值为零的解；所有解仅差加法常数。特别地，零通量问题要求 $\nu(K)=0$。

**证明。** 以常数 $v=1$ 作测试即得兼容条件。反过来，右端在 $\mathcal F_\circ$ 上由 $(|\nu|(K)+\sum_i|c_i|)\sqrt{D_R E(v)}$ 控制，故由 Hilbert 空间 Riesz 表示得到唯一的均值零解。任意 $v\in\mathcal F$ 都能减去均值化为该子空间的测试函数；兼容条件使右端在常数测试上为零，左端也为零，所以方程对所有 $v$ 成立。若两个解相减，对差本身取测试可得能量零，从而由第六章点值界知差是常数。再用第十章 Gauss–Green 公式，规定的 $c_i$ 确实就是边界通量。

**例 11.2（两份相反的点源）。** 若 $x,y\in K\setminus V_0$ 不同，零通量源 $\delta_x-\delta_y$ 有均值零解。它和第六章的电阻代表元 $v_{xy}$ 只差一个常数；由测试 $v=u$，得到 $u(x)-u(y)=E(u)=R(x,y)$。这也解释了为什么单独一份正点源在绝热垫片上没有静态解，而两份相反的点源可以有。

## 11.2 常数占一位，剩余仍是紧谱

$\mathcal F_\circ$ 在 $H_\circ$ 中稠密：先用在 $H$ 稠密的 $\mathcal F_0$ 逼近，再逐项减去均值。包含 $\mathcal F_\circ\hookrightarrow H_\circ$ 也紧。确切地说，[第六章](06_resistance_metric_and_energy_space.md)习题 6.4 的分块调和逼近给
$$
\|u-H_m u\|_\infty\le C_0\rho^m\sqrt{E(u)},\qquad \rho=\sqrt{3/5},
$$
把 $H_m u$ 减去其均值就留在 $H_\circ$。和均值为零的 $u$ 相比，误差最多变成原上界的两倍，因此包含映射是有限秩逼近的算子范数极限。

**定理 11.3（Neumann 谱与变分公式）。** 存在 $H$ 中一组正交归一的 Neumann 特征函数 $(\psi_j)_{j\ge1}\subset\mathcal F$，对应按重数排列的 $0=\lambda_1^N<\lambda_2^N\le\lambda_3^N\le\cdots\to\infty$，满足
$$
E(\psi_j,v)=\lambda_j^N\langle\psi_j,v\rangle_2
\qquad(v\in\mathcal F).
$$
可取 $\psi_1=1$，且 $\mathcal F$ 中任意 $u$ 有 $E(u)=\sum_j\lambda_j^N|\langle u,\psi_j\rangle_2|^2$。从而
$$
\lambda_j^N=\inf_{\substack{W\subset\mathcal F\\\dim W=j}}\,
            \max_{u\in W\setminus\{0\}}\frac{E(u)}{\|u\|_2^2}.
$$

**证明。** 在 $H_\circ$ 上对 $f$ 用定理 11.1 解零通量、均值零且源为 $f\,\mu$ 的弱方程，得逆算子 $G_N$。第 11.1 节和 Riesz 表示给从 $H_\circ$ 到 $\mathcal F_\circ$ 的有界性，再经紧包含知 $G_N$ 在 $H_\circ$ 上紧。由弱方程对两个解相互测试，有 $\langle f,G_N g\rangle_2=E(G_N f,G_N g)$，所以它自伴非负；若 $G_N f=0$，则 $f$ 与稠密的 $\mathcal F_\circ$ 正交而为零。应用第八章所用的紧自伴谱定理，得到 $H_\circ$ 的正交归一基，取特征值的倒数作为正的 $\lambda_j^N$（$j\ge2$）。补入常数即得 $H$ 的基；正频弱式对任意 $v$ 只需先减去其均值。因 $\mu$ 对 $V_0$ 无原子，第十章公式表明这些弱本征函数的角点通量确为零。

在能量内积下，$j\ge2$ 的 $\psi_j/\sqrt{\lambda_j^N}$ 为一组正交归一向量。若 $u\in\mathcal F_\circ$ 与它们全都能量正交，由弱本征式即知它与 $H_\circ$ 的正交基全都 $L^2$ 正交，故 $u=0$。用能量 Parseval 等式得到所述平方和，补上常数不改变式子。最后，从前 $j$ 个特征函数张成的空间可得变分式的上界；任意 $j$ 维子空间都有非零向量与头 $j-1$ 个特征函数 $L^2$ 正交；用平方和下界其比值，即得反向不等式。

## 11.3 三个角带来恰可控制的谱偏移

用 $\lambda_j^D$ 表示第八章的 Dirichlet 特征值（首项严格正），两个序列在本章起都从 $j=1$ 编号，Neumann 序列包括零模。

**定理 11.4（边界互嵌与热迹差）。** 每个 $j\ge1$ 都有
$$
\lambda_j^N\le\lambda_j^D\le\lambda_{j+3}^N.
$$
以 $N_N(\Lambda),N_D(\Lambda)$ 分别记不超过 $\Lambda$ 的特征值数（计重数），则 $0\le N_N(\Lambda)-N_D(\Lambda)\le3$。对 $t>0$，两边热迹还满足
$$
0\le \sum_j e^{-t\lambda_j^N}-\sum_j e^{-t\lambda_j^D}\le3.
$$

**证明。** $\mathcal F_0\subset\mathcal F$，所以第八章的 Dirichlet 变分式在较小的类上取下确界，给第一个比较。相反，取前 $j+3$ 个 Neumann 模式所张成的空间，对其施加 $u|_{V_0}=0$，三条线性方程使剩余维数至少为 $j$。选其中的任一 $j$ 维子空间，能量比值至多 $\lambda_{j+3}^N$，由 Dirichlet 变分式得第二个比较。两个序列的关系给计数界：前半句给 $N_D\le N_N$，后半句在 $N_N(\Lambda)\ge4$ 时给 $N_D(\Lambda)\ge N_N(\Lambda)-3$，其余直接从 $N_D\ge0$ 得出。

由第九章对 $N_D$ 的多项式上界，$N_N$ 只差有限常数，所以两个热迹均收敛。对任何非负离散谱 $N$，包括零特征值，
$$
\sum_j e^{-t\lambda_j}=t\int_0^\infty e^{-t\Lambda}N(\Lambda)\,d\Lambda,
$$
这是对每一项使用 $\int_{\lambda_j}^\infty t e^{-t\Lambda}\,d\Lambda=e^{-t\lambda_j}$ 后用 Tonelli。代入计数差的界便得热迹差。

因此换边界条件不改变第九章由 $N_D$ 夹逼出的谱指数；更精确地说，$N_N$ 与 $N_D$ 在高频只差有界的计数。这个结论既不表明同序号的特征值之差有固定上界，也不把二者的特征函数识别为同一组。

## 习题

<div data-mb-exercise="ch11-ex01">

**习题 11.1。** 给定 $x\in K\setminus V_0$，解释单点源 $\nu=\delta_x$ 为什么不能满足零通量。若允许给第零角指定通量，另两角仍保持零，该通量只能取多少？证明存在唯一均值零解。

</div>

<div data-mb-exercise="ch11-ex02">

**习题 11.2。** 取 $\nu=\mu$，规定通量 $(-1,0,0)$。从零边界的 Dirichlet 解 $g$ 出发，求须补的调和函数的一个边值向量（可先不要求最后解均值为零），再说明怎样归一化。

</div>

<div data-mb-exercise="ch11-ex03">

**习题 11.3。** 若只在 $p_0$ 固定零值、其余二角在能量变分中自由，记在 $\mathcal F_{p_0}$ 上按维数得到的变分数为 $\lambda_j^P$。证明 $\lambda_j^N\le\lambda_j^P\le\lambda_{j+1}^N$ 与 $\lambda_j^P\le\lambda_j^D\le\lambda_{j+2}^P$。

</div>

<div data-mb-exercise="ch11-ex04">

**习题 11.4。** 用电阻直径和概率测度的方差恒等式给出 $\lambda_2^N\ge 2/D_R$。如果只用 $\|u\|_\infty^2\le D_R E(u)$，能得到的直接下界是多少？

</div>

<div data-mb-exercise="ch11-ex05">

**习题 11.5。** 在均匀测度下令 $h_0,h_1$ 为第十章的调和基。用顶点置换对称和一级三胞元上的调和数据，求 $\|h_0-h_1\|_2^2$，并以此给出 $\lambda_2^N$ 的一个数值上界。提示：对任意边值 $b$，函数 $E_\mu(b)=\int (H_0 b)^2d\mu$ 是置换不变的二次型，在零均值边值平面上是 $\sum_i b_i^2$ 的常倍数。

</div>

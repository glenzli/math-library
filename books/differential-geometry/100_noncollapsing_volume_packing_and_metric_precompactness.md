# 第一百章　球体积比较、有限网与 Gromov–Hausdorff 预紧性

局部不塌缩提供小尺度球体积下界。结合 Ricci 曲率下界所导出的模型球体积上界，可控制任意分离点集的基数，构造定量有限覆盖，并建立不同尺度下的距离矩阵紧性。本章由此证明固定半径观察球的 Gromov–Hausdorff 预紧性，区分这一度量结论与光滑几何紧性。

## 100.1 体积比较与分离集的基数界

设 $(M^n,g)$ 完备连通，固定 $x\in M$、$R>0$ 以及 $s_0>0$。假设在 $B(x,R+s_0)$ 上有
$$
 \operatorname{Ric}\ge-(n-1)K g,\quad K\ge0,
$$
并且对所有 $y\in\overline B(x,R)$ 和 $0<s\le s_0$，
$$
 \operatorname{Vol}B(y,s)\ge\kappa s^n,\qquad \kappa>0 .
 \tag{100.1}
$$
后一条件可在具体 Ricci 流上来自第九十八章，也可由其他方式给出。

用第十七章的模型记号 $V_{-K}(\rho)$。虽然上述 Ricci 下界只在一个球域内给出，对中心 $x$、半径 $\rho<R+s_0$ 的 Bishop–Gromov 上界仍然有效。理由是第 17.2 节的径向比较只沿从 $x$ 发出的最短段使用 Ricci 下界，直到切割时刻或半径 $\rho$ 为止；这样的整条最短段都在 $B(x,R+s_0)$ 内。因此
$$
 \operatorname{Vol} B(x,\rho)\le V_{-K}(\rho)
                    \quad(0<\rho<R+s_0).
 \tag{100.2}
$$

固定 $0<\epsilon\le s_0$，称 $\{y_1,\ldots,y_N\}\subset\overline B(x,R)$ 为一个 $\epsilon$-分离集，如果所有不同的点之间距离至少 $\epsilon$。由三角不等式，开球 $B(y_i,\epsilon/2)$ 两两不交，且均被 $B(x,R+\epsilon/2)$ 包含。用 (100.1) 和 (100.2)，

选择的是开小球。若存在共同点，两中心距离严格小于 $\epsilon/2+\epsilon/2=\epsilon$，与分离矛盾；若中心位于闭大球，任意开小球点到 $x$ 的距离仍严格小于 $R+\epsilon/2$。由于 $\epsilon/2\le s_0/2<s_0$，(100.2) 的局部适用半径条件也得到满足。
$$
 N\kappa(\epsilon/2)^n
    \le \operatorname{Vol}B(x,R+\epsilon/2)
    \le V_{-K}(R+\epsilon/2).
$$
因此
$$
 \boxed{N\le\frac{2^n V_{-K}(R+\epsilon/2)}{\kappa\,\epsilon^n}.}
 \tag{100.3}
$$
该估计不依赖各小球的具体形状，也不要求它们具有嵌入 Euclidean 坐标球的结构，只利用互不相交、统一小球体积下界及包含球的体积上界。

模型体积还可给出一个显式的粗估计。若 $K>0$，$s_{-K}(r)=\sinh(\sqrt K r)/\sqrt K$；利用 $\sinh z=\int_0^z\cosh t\,dt\le z e^z$，有 $s_{-K}(r)\le r e^{\sqrt K r}$。$K=0$ 时 $s_0(r)=r$ 同样适用。所以
$$
 V_{-K}(r)\le\omega_n r^n e^{(n-1)\sqrt K r}.
 \tag{100.4}
$$
从而 (100.3) 在固定观察范围内，随着 $\epsilon$ 缩小至零，点数上界至多按 $\epsilon^{-n}$ 的阶增长，常数依赖 $\kappa,K,n,R,s_0$。

## 100.2 有限覆盖与嵌套网

由完备性及 Hopf–Rinow 定理，闭球 $\overline B(x,R)$ 紧。从 $x$ 开始构造分离点集；若已有点的 $\epsilon$ 球尚未覆盖闭球，则选取一个未覆盖点，它到所有已有点的距离均至少为 $\epsilon$。由 (100.3)，这一过程在有限步后停止，所得分离集 $F_\epsilon$ 的 $\epsilon$ 邻域覆盖整个闭球，称为一个 $\epsilon$-网。

这里采用“$\epsilon$-网”表示每点到网的距离小于或等于 $\epsilon$ 的有限覆盖；上述贪心构造实际获得严格小于 $\epsilon$ 的覆盖（使用开球）。对极限空间使用非严格半径不等式即可。

闭球上的距离采用环境距离 $d_g$ 的限制，而非要求连接路径完全位于闭球内的内在长度距离；后者可能给出不同数值。本章的分离点与有限覆盖估计均针对前者。

同一个固定球上的网格当然总是有限，但这里的关键在于网格点数上界只依赖几何预算中的常数，例如一序列放大后的流形可共同使用它。为了在更细尺度上仍保留已经观察到的点，取 $\epsilon_k=2^{-k}\min(s_0,1)$。从包含基点的第一级网格出发，再在每个下一层中从已有点开始补充 $\epsilon_{k+1}$-分离点；因为旧点之间原有间距至少 $\epsilon_k>\epsilon_{k+1}$，可保持嵌套：
$$
 F_{\epsilon_1}\subset F_{\epsilon_2}\subset\cdots,\qquad
 |F_{\epsilon_k}|\le N_k
     :=\left\lceil\frac{2^nV_{-K}(R+\epsilon_k/2)}
                         {\kappa\epsilon_k^n}\right\rceil .
 \tag{100.5}
$$

## 100.3 距离矩阵的对角极限及完备化

设有一序列完整连通黎曼流形 $(M_j,g_j,x_j)$，其观察闭球 $X_j=\overline B_{g_j}(x_j,R)$ 对共同的 $n,\kappa,K,s_0,R$ 满足上述假设。所以 $\operatorname{diam}X_j\le2R$，且每一级网格都可按 (100.5) 构造。第一级网格的点数在整数 $1,\ldots,N_1$ 内；由取子列可使其固定为 $m_1$。以 $x_j$ 为编号一，给所有网格点编号，并在构造下一层时让已有编号不变。

为明确对角构造，可先在每个 $X_j$ 内独立构造全部嵌套网，给各层旧标签保留原序号，然后对第一级同时固定点数并取距离矩阵收敛子列。后续第 $k$ 级在上一子列上重复这两次有限维紧性选择；编号一始终为基点，故标签的跨层距离一致。

对每一级重复子列构造：在上一阶段所得无限子列中再取子列，使第 $k$ 级网的点数固定为 $m_k\le N_k$；随后利用 $m_k\times m_k$ 距离矩阵的各项均处于紧区间 $[0,2R]$，再取逐项收敛子列。各子列依次嵌套，最终取对角子列，使每个固定 $k$ 的点数稳定且对应距离矩阵逐项收敛。

令 $I=\bigcup_k\{1,\ldots,m_k\}$ 为标签集合。对 $a,b\in I$ 任意固定，在足够高的一层内都有这两个标签，定义 $d_\infty(a,b)$ 为相应距离的极限。对称性、非负性、三角不等式都由逐项极限保持。若 $a\ne b$，它们在某个固定网格层已有，因此在全部对应序列点中距离至少为那一层的 $\epsilon_k$，故 $d_\infty(a,b)>0$。这就得到了一个可能可数的度量空间；给它作完备化，记为 $X_\infty$，并保留基点标签一。

具体地，若第 $k$ 级的距离矩阵收敛，则任何更高层中属于 $\{1,\ldots,m_k\}$ 的子块具有同一极限，因为标签未改变且后续序列均为子列。因此 $d_\infty$ 定义不依赖所选层级。对任意 $a\ne b$，取包含两者的固定层，距离的统一正下界由该层分离性给出。

要证明 $X_\infty$ 紧，仍利用每一层有限网格。对于任何标签 $b\in I$，把它放到至少含第 $k$ 层的一层网格内；由于第 $k$ 层覆盖 $X_j$，在每个足够靠后的 $j$ 有
$$
 \min_{1\le a\le m_k}d_{g_j}(y_{j,a},y_{j,b})\le\epsilon_k .
$$
这一组有限距离全部有极限，故
$$
 \min_{1\le a\le m_k}d_\infty(a,b)\le\epsilon_k .
$$
由连续性，有限网覆盖推广至完备化的每个点，故 $X_\infty$ 全有界且完备，从而紧。该构造不以极限空间具有流形结构为前提。

例如令标签序列 $b_j\to b$ 于完成空间，则 $b\mapsto\min_{a\le m_k}d_\infty(a,b)$ 是有限个 $1$-Lipschitz 函数的最小值，仍连续（甚至 $1$-Lipschitz），故由标签集上的上界可延拓至所有极限点。给定任意正覆盖公差，选择 $\epsilon_k$ 严格小于该公差即得有限开球覆盖。

## 100.4 对应扭曲与 Gromov–Hausdorff 收敛

两个紧度量空间 $X,Y$ 之间的一个对应，是关系 $\mathcal C\subset X\times Y$，其在两个因子上的投影都满射。定义扭曲量
$$
 \operatorname{dis}(\mathcal C)
   =\sup_{(x,y),(x',y')\in\mathcal C}|d_X(x,x')-d_Y(y,y')|.
$$
紧度量空间的 Gromov–Hausdorff 距离可由 $\tfrac12\inf_\mathcal C\operatorname{dis}(\mathcal C)$ 定义。我们直接展示对上述子列，扭曲可以任意小。

固定第 $k$ 级网格。记 $\eta_{j,k}$ 为此级网格的距离矩阵与极限矩阵的最大误差，故对固定 $k$，$\eta_{j,k}\to0$。将下列点对组成一个对应：对每个标签 $a\le m_k$，把所有离 $y_{j,a}$ 至多 $\epsilon_k$ 的 $X_j$ 点，与所有离极限标签 $a$ 至多 $\epsilon_k$ 的 $X_\infty$ 点配对。两边的覆盖已证明，所以投影满射；也包含基点的对应。

若两对点分别由标签 $a,b$ 配对，三次使用三角不等式得距离误差至多 $4\epsilon_k+\eta_{j,k}$。因此

更明确地，若 $(x,y)$ 与 $(x',y')$ 分别使用标签 $a,b$，则 $|d_{X_j}(x,x')-d_{X_j}(y_{j,a},y_{j,b})|\le2\epsilon_k$，极限空间一侧有同样估计；网格距离矩阵的差至多 $\eta_{j,k}$。三项相加即为所述扭曲界，因而对应同时可实现基点配对。
$$
 d_{\mathrm{GH}}(X_j,X_\infty)
           \le2\epsilon_k+\frac12\eta_{j,k}.
 \tag{100.6}
$$
先固定 $k$ 并令 $j\to\infty$，再令 $k\to\infty$，得到 $X_j\to X_\infty$。由此建立具有给定统一体积上下界的固定闭球的度量预紧性，并保留基点对应。此结论不是整个流形所有半径兼容的光滑收敛定理；距离收敛不直接控制坐标导数、光滑极限曲率或注入半径。

## 习题

<div data-mb-exercise="ch100-ex01">

**练习 100.1。** 若 $K=0$，用 (100.3) 写出显式的 $\epsilon$ 分离集点数上界。对 $0<\epsilon\le R$，证明该点数至多为 $C(R/\epsilon)^n$，并写出一个只依赖 $n,\kappa$ 的可用常数。

</div>

<div data-mb-exercise="ch100-ex02">

**练习 100.2。** 若完备连通流形满足全局 $\operatorname{Ric}\ge0$，且已知 $V_x(2R)=\operatorname{Vol}B(x,2R)\ge\nu(2R)^n$，证明对 $y\in\overline B(x,R)$、$0<s\le3R$ 有 $V_y(s)\ge \nu(2/3)^n s^n$。用到第十七章的体积比方向及球包含关系。

</div>

<div data-mb-exercise="ch100-ex03">

**练习 100.3。** 对一般共同 $K\ge0$，由 (100.4) 与 (100.5) 给出一个显式 $N_k$ 上界，说明随网格尺度按二进制变细，点数上界最多按 $2^{kn}$ 增长。

</div>

<div data-mb-exercise="ch100-ex04">

**练习 100.4。** 对距离区间 $[0,a]$ 与 $[0,b]$（$a,b>0$），构造一个扭曲量为 $|a-b|$ 的对应，并证明两者 Gromov–Hausdorff 距离为 $|a-b|/2$。也给出当一个区间退化为单点时的结果。

</div>

<div data-mb-exercise="ch100-ex05">

**练习 100.5。** 设两个紧度量空间各有一个 $\epsilon$-网格，且两网格点数相同并逐一编号，对应距离矩阵的最大误差至多 $\eta$。重新构造一个对应，证明距离上界为 $2\epsilon+\eta/2$。如果两个网格点数不同，为什么本题的逐一配对论证不能直接使用？

</div>

[查看本章题解](SOLUTIONS.md#第一百章)

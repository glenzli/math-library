# 第一百章　球的体积既不能太小也不能太大，为什么就能用有限网格观察几何

前面章节从熵单调性推出局部球体积下界。这个结论首先是关于测度的，而我们常常更关心放大区域后还能不能用有限数量的点逼近整个距离结构。把球体积下界与 Ricci 曲率下界给出的模型球体积上界合在一起，可以控制分离点的数量，再逐层提高观察精度。本章证明这种纯度量紧性，并说明它与光滑几何紧性之间还存在距离。

## 100.1 分离点会消耗体积预算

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
这个估计不需要知道每个小球的确切形状，也不要求它们是嵌入的 Euclidean 坐标球。它只使用分离造成的互不相交，以及每个球至少耗费一定体积。

模型体积还可给出一个显式的粗估计。若 $K>0$，$s_{-K}(r)=\sinh(\sqrt K r)/\sqrt K$；利用 $\sinh z=\int_0^z\cosh t\,dt\le z e^z$，有 $s_{-K}(r)\le r e^{\sqrt K r}$。$K=0$ 时 $s_0(r)=r$ 同样适用。所以
$$
 V_{-K}(r)\le\omega_n r^n e^{(n-1)\sqrt K r}.
 \tag{100.4}
$$
从而 (100.3) 在固定观察范围内，随着 $\epsilon$ 缩小至零，点数上界至多按 $\epsilon^{-n}$ 的阶增长，常数依赖 $\kappa,K,n,R,s_0$。

## 100.2 由分离取得有限覆盖

完备性和 Hopf–Rinow 使闭球 $\overline B(x,R)$ 紧。可从 $x$ 开始选择分离点：若目前的 $\epsilon$ 球仍未覆盖闭球，就从未覆盖处再选一个点，于是与已有所有点的距离都至少为 $\epsilon$。由 (100.3)，此过程不可能永远继续。停止时得到一个有限分离集 $F_\epsilon$，其 $\epsilon$ 邻域覆盖整个闭球。称这样的有限集为一个 $\epsilon$-网格。

注意本章闭球上使用的是环境距离 $d_g$ 的限制；若改用必须全程留在闭球内的路径长度距离，可能改变点之间的距离，因此不能不加证明地改用后者。式 (100.3) 和网格覆盖均直接针对环境距离。

同一个固定球上的网格当然总是有限，但这里的关键在于网格点数上界只依赖几何预算中的常数，例如一序列放大后的流形可共同使用它。为了在更细尺度上仍保留已经观察到的点，取 $\epsilon_k=2^{-k}\min(s_0,1)$。从包含基点的第一级网格出发，再在每个下一层中从已有点开始补充 $\epsilon_{k+1}$-分离点；因为旧点之间原有间距至少 $\epsilon_k>\epsilon_{k+1}$，可保持嵌套：
$$
 F_{\epsilon_1}\subset F_{\epsilon_2}\subset\cdots,\qquad
 |F_{\epsilon_k}|\le N_k
     :=\left\lceil\frac{2^nV_{-K}(R+\epsilon_k/2)}
                         {\kappa\epsilon_k^n}\right\rceil .
 \tag{100.5}
$$

## 100.3 距离矩阵如何给出一个极限空间

设有一序列完整连通黎曼流形 $(M_j,g_j,x_j)$，其观察闭球 $X_j=\overline B_{g_j}(x_j,R)$ 对共同的 $n,\kappa,K,s_0,R$ 满足上述假设。所以 $\operatorname{diam}X_j\le2R$，且每一级网格都可按 (100.5) 构造。第一级网格的点数在整数 $1,\ldots,N_1$ 内；由取子列可使其固定为 $m_1$。以 $x_j$ 为编号一，给所有网格点编号，并在构造下一层时让已有编号不变。

第三级等后续过程可依次进行：在前面已经取好的无限子序列中取子列，使第 $k$ 级网格点数固定为 $m_k\le N_k$；此后在这个子列中，$m_k\times m_k$ 的距离矩阵各项位于紧区间 $[0,2R]$，再取子列使它逐项收敛。所有这些子列嵌套，取对角子列，便可同时保证每个固定 $k$ 的点数稳定与距离矩阵收敛。

令 $I=\bigcup_k\{1,\ldots,m_k\}$ 为标签集合。对 $a,b\in I$ 任意固定，在足够高的一层内都有这两个标签，定义 $d_\infty(a,b)$ 为相应距离的极限。对称性、非负性、三角不等式都由逐项极限保持。若 $a\ne b$，它们在某个固定网格层已有，因此在全部对应序列点中距离至少为那一层的 $\epsilon_k$，故 $d_\infty(a,b)>0$。这就得到了一个可能可数的度量空间；给它作完备化，记为 $X_\infty$，并保留基点标签一。

要证明 $X_\infty$ 紧，仍利用每一层有限网格。对于任何标签 $b\in I$，把它放到至少含第 $k$ 层的一层网格内；由于第 $k$ 层覆盖 $X_j$，在每个足够靠后的 $j$ 有
$$
 \min_{1\le a\le m_k}d_{g_j}(y_{j,a},y_{j,b})\le\epsilon_k .
$$
这一组有限距离全部有极限，故
$$
 \min_{1\le a\le m_k}d_\infty(a,b)\le\epsilon_k .
$$
由连续性，这条有限网格覆盖关系推广到完成空间中的每个点。它表明 $X_\infty$ 全有界，且按构造完备，因而紧。极限的紧性并不要求它在一开始就具有流形结构。

## 100.4 从距离矩阵的逼近得到对应意义下的收敛

两个紧度量空间 $X,Y$ 之间的一个对应，是关系 $\mathcal C\subset X\times Y$，其在两个因子上的投影都满射。定义扭曲量
$$
 \operatorname{dis}(\mathcal C)
   =\sup_{(x,y),(x',y')\in\mathcal C}|d_X(x,x')-d_Y(y,y')|.
$$
紧度量空间的 Gromov–Hausdorff 距离可由 $\tfrac12\inf_\mathcal C\operatorname{dis}(\mathcal C)$ 定义。我们直接展示对上述子列，扭曲可以任意小。

固定第 $k$ 级网格。记 $\eta_{j,k}$ 为此级网格的距离矩阵与极限矩阵的最大误差，故对固定 $k$，$\eta_{j,k}\to0$。将下列点对组成一个对应：对每个标签 $a\le m_k$，把所有离 $y_{j,a}$ 至多 $\epsilon_k$ 的 $X_j$ 点，与所有离极限标签 $a$ 至多 $\epsilon_k$ 的 $X_\infty$ 点配对。两边的覆盖已证明，所以投影满射；也包含基点的对应。

若两对点分别由标签 $a,b$ 配对，三次使用三角不等式得距离误差至多 $4\epsilon_k+\eta_{j,k}$。因此
$$
 d_{\mathrm{GH}}(X_j,X_\infty)
           \le2\epsilon_k+\frac12\eta_{j,k}.
 \tag{100.6}
$$
先固定 $k$ 令 $j\to\infty$，再令 $k\to\infty$，即可证明 $X_j\to X_\infty$。这给在所列统一体积上下界条件下固定闭球的度量预紧性，并且保留了基点的对应关系。它并非关于整个流形及所有半径同时兼容的光滑收敛定理；例如距离收敛并不会直接给出坐标导数、光滑极限曲率或者统一注入半径。下一章将把这条度量预算应用到 Ricci 流的曲率缩放。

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

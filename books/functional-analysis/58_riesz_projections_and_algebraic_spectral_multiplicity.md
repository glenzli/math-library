# 第五十八章　Riesz 投影、根空间与谱簇稳定性

非自伴紧算子的非零谱点可以具有非平凡的广义特征空间，预解算子可能具有高阶极点。由解析 Fredholm 定理，非零孤立谱点附近的预解算子具有有限秩 Laurent 主部。本章利用 Laurent 系数恢复根空间及代数重数，再将 Riesz 投影推广到包围整个谱簇的围道积分，证明其谱分解及范数扰动稳定性。

## 58.1 紧算子非零谱点的 Laurent 展开

设 $K$ 为复 Hilbert 空间 $H$ 上的紧算子，并令 $\lambda_0\ne0$ 为其谱点。考虑预解
$$
 R(z)=(zI-K)^{-1}.
$$
由第十四章或者解析 Fredholm 定理可知非零谱点为孤立点；可选择以 $\lambda_0$ 为中心、不含零及其他谱点的圆盘。因为在连通域 $\mathbb C\setminus\{0\}$ 上，$zI-K=z(I-K/z)$ 是全纯 Fredholm 指数零族（且当 $|z|>\|K\|$ 可逆），故定理 57.2 给出 $R(z)$ 在该谱点附近的 Laurent 展开
$$
 R(z)=\sum_{j=-p}^\infty (z-\lambda_0)^j R_j,\qquad p\ge1,\quad R_{-p}\ne0,
$$
其中负次项皆有限秩，展开在相应去心圆盘中按算子范数收敛。定义
$$
 P=R_{-1}
    =\frac{1}{2\pi i}\int_\Gamma R(z)\,dz ,
$$
$\Gamma$ 为这个去心圆盘内绕中心一次的正向圆周。积分在算子范数拓扑下定义，等式来自 Laurent 展开的逐项积分。$P$ 称作该孤立谱点的 Riesz 投影。

**定理 58.1（根空间的恢复）。** 令 $N=K-\lambda_0 I$。则 $P$ 是有限秩投影，且
$$
 \operatorname{ran}P=\ker N^p
 =\bigcup_{k\ge1}\ker N^k.
$$
此外 $P$ 与 $K$ 交换，$N$ 在 $\operatorname{ran}P$ 上为幂零算子，而 $\lambda_0 I-K$ 在 $\ker P$ 上有有界逆。

**证明。** 将 Laurent 展开代入 $((z-\lambda_0)I-N)R(z)=I$ 比较系数，得到
$$
 NR_{-p}=0,\qquad NR_j=R_{j-1}\ (-p<j\le-1),
 \qquad R_{-1}-NR_0=I .
$$
由递推关系得 $N^pP=0$，故 $\operatorname{ran}P\subseteq\ker N^p$。反之，若有某 $k\ge1$ 使 $N^kx=0$，则直接验证
$$
 R(z)x=\sum_{\ell=0}^{k-1}
       \frac{N^\ell x}{(z-\lambda_0)^{\ell+1}}.
$$
事实上，对右端施加算子 $(z-\lambda_0)I-N$，逐项抵消后得 $x$，故在可逆点等于预解算子作用。比较负一次项系数就得到 $Px=x$。所以每个广义特征向量都是 $P$ 的固定向量。因此
$$
 \operatorname{ran}P\subseteq\ker N^p
 \subseteq\bigcup_{k\ge1}\ker N^k\subseteq\ker(I-P)
 \subseteq\operatorname{ran}P,
$$
由此得所需空间等式，并推出 $P^2=P$。进一步由递推关系 $R_{-p}=N^{p-1}P\ne0$，可知 $N$ 在 $\operatorname{ran}P$ 上的精确幂零指数为 $p$。$P$ 的有限秩来自解析 Fredholm 主部的性质。

预解算子 $R(z)$ 与 $K$ 交换，并且同一算子在不同参数处的预解算子两两交换；后者可由预解恒等式导出，亦可由两个可逆算子 $zI-K$ 与 $wI-K$ 相互交换直接推出。因此积分得到的 $P$ 与 $K$ 及每个预解算子均交换，也与 Laurent 系数 $R_0$ 交换（可由围道积分提取该系数）。所以 $\operatorname{ran}P$ 与 $\ker P$ 都是 $K$ 不变空间，$R_0$ 也保持它们。常数项公式 $R_{-1}-NR_0=I$ 与来自右逆恒等式的 $R_{-1}-R_0N=I$ 给
$$
 (\lambda_0 I-K)R_0=R_0(\lambda_0 I-K)=I-P.
$$
限制到 $\ker P$，可知 $\lambda_0 I-K=-N$ 在该空间的有界逆为 $R_0|_{\ker P}$。而在 $\operatorname{ran}P$ 上 $N^p=0$，已由前面证明。

将 $\operatorname{rank}P$ 称为谱点的代数重数（广义特征空间维数），普通特征空间维数 $\dim\ker(K-\lambda_0I)$ 则称为几何重数。它们在非自伴情形下不必相等。比如一个大小为二的 Jordan 块
$$
 J=\begin{pmatrix}\lambda_0&1\\0&\lambda_0\end{pmatrix}
$$
有几何重数一、代数重数二；若 $T=J\oplus0$ 作用在 Hilbert 空间与额外无限维空间的直和上，且 $\lambda_0\ne0$，上述重数差异仍成立。在该块上预解主部为 $(z-\lambda_0)^{-1}I+(z-\lambda_0)^{-2}(J-\lambda_0I)$，而其余直和分量的预解在该谱点附近全纯。

## 58.2 围道谱投影及谱分解

上面的极点证明利用紧算子性质。如果只是需要将一个有界算子沿谱的某个间隙切成两部分，并不需要紧性。以下关于围道分解及范数扰动的论证不需要内积，设 $X$ 是非零复 Banach 空间，$T\in\mathcal B(X)$。取一个按逆时针正向定向的圆周 $\Gamma$，其每一点都在 $T$ 的预解集中。定义
$$
 P_\Gamma(T)=\frac1{2\pi i}\int_\Gamma(zI-T)^{-1}\,dz.
$$

**定理 58.2（围道谱分解）。** $P_\Gamma(T)$ 是与 $T$ 交换的有界投影，其值域与核均为闭的不变子空间。将 $T$ 分别限制到 $P_\Gamma(T)$ 的值域与核上，前者的谱包含在 $\Gamma$ 的内部，后者的谱包含在外部；二者的谱的并就是原来的谱（零空间的限制算子视为没有谱）。

**证明。** 记 $R_T(z)=(zI-T)^{-1}$。首先 $R_T(z)$ 与 $T$ 交换，所以积分所得算子也与 $T$ 交换。由于 $\Gamma$ 紧且包含于开预解集，可取同心的内外圆周 $\Gamma_1,\Gamma_2$，使其闭环带包含于预解集。对预解的算子值全纯函数使用 Cauchy 定理（先应用任意连续线性泛函，再由 Hahn–Banach 分离点），两个圆周的积分均等于原投影。用预解恒等式
$$
 R_T(z)R_T(w)=\frac{R_T(w)-R_T(z)}{z-w}
$$
对 $z\in\Gamma_2,w\in\Gamma_1$ 作二重围道积分。第一项先对外圈 $z$ 积分得到 $2\pi iR_T(w)$；第二项先对内圈 $w$ 积分为零（$z$ 在圈外）。所以
$$
 P_\Gamma(T)^2=P_\Gamma(T).
$$
值域与核因此闭且直和为整个 Banach 空间；它们因交换关系为 $T$ 的不变空间。

再对任意不在圆周上的复数 $\zeta$，定义
$$
 Q(\zeta)=\frac1{2\pi i}\int_\Gamma
                  \frac{R_T(z)}{z-\zeta}\,dz.
$$
利用 $(\zeta I-T)R_T(z)=I-(z-\zeta)R_T(z)$，得
$$
 (\zeta I-T)Q(\zeta)
 =Q(\zeta)(\zeta I-T)
 =\begin{cases}
 I-P_\Gamma(T),&\zeta\text{ 在圈内},\\
 -P_\Gamma(T),&\zeta\text{ 在圈外}.
 \end{cases}
$$
$Q(\zeta)$ 与 $P_\Gamma(T)$ 交换，因为不同预解算子相互交换。因此当 $\zeta$ 位于圆周内部时，$Q(\zeta)$ 是 $\zeta I-T$ 在投影核上的逆；位于圆周外部时，$-Q(\zeta)$ 是 $\zeta I-T$ 在投影值域上的逆。圆周本身位于原预解集，原逆也与投影交换，故两个限制算子均有界可逆。最后对有界投影的直和分解，算子整体可逆恰好等价于两个限制算子都可逆（其逆由两个限制算子的逆与投影构造），故原算子的谱为两个限制算子谱的并集。

若 $X$ 为 Hilbert 空间、$T$ 紧且圆周内部不含零，则其中只有有限个非零孤立谱点，围道积分可以分解成多个小围道的和。每个小围道投影秩有限。对属于另一谱点 $\lambda_j$ 的根向量 $x$，预解作用于 $x$ 的有限 Laurent 式只在 $\lambda_j$ 有极点，因此在不包围 $\lambda_j$ 的小围道上积分为零。故不同谱点对应的投影相互湮灭。因此大围道投影的秩等于其内部各特征值代数重数之和，而不只是不同谱点的数量。

## 58.3 谱投影的范数扰动稳定性

令 $\Gamma$ 如上，设
$$
 M=\max_{z\in\Gamma}\|(zI-T)^{-1}\|.
$$
这是整条围道上预解范数的统一上界。一般复 Banach 空间上的有界算子，Neumann 级数表明以 $z$ 为中心、半径 $\|(zI-T)^{-1}\|^{-1}$ 的开圆盘位于预解集中，故 $\operatorname{dist}(z,\sigma(T))^{-1}\le\|(zI-T)^{-1}\|$；只能由谱距得到下界。对于复 Hilbert 空间上的正规算子，谱定理给等号，但这一等式在一般 Banach 空间上及非正规 Hilbert 算子的情形并不保证成立。

**定理 58.3（围道投影的定量稳定性）。** 若有界扰动 $E$ 满足 $M\|E\|<1$，则 $\Gamma$ 仍位于 $T+E$ 的预解集，并且
$$
 \|P_\Gamma(T+E)-P_\Gamma(T)\|
 \le\frac{\operatorname{length}(\Gamma)}{2\pi}
                 \frac{M^2\|E\|}{1-M\|E\|}.
$$
如果右侧严格小于一且原投影有限秩，那么新投影也是有限秩且秩相同。

**证明。** 对 $z\in\Gamma$，
$$
 zI-(T+E)=(I-ER_T(z))(zI-T).
$$
第一因子由 Neumann 级数可逆，其逆的范数不超过 $1/(1-M\|E\|)$，所以新预解存在且
$$
 \|R_{T+E}(z)\|\le\frac{M}{1-M\|E\|}.
$$
又由预解差公式
$$
 R_{T+E}(z)-R_T(z)=R_{T+E}(z)E R_T(z)
$$
得预解差的范数上界 $M^2\|E\|/(1-M\|E\|)$。对围道积分应用积分范数不等式，即得结论。

设两个投影分别记为 $P_0,P_1$，它们不必正交。若 $\|P_0-P_1\|<1$，则 $P_1:\operatorname{ran}P_0\to\operatorname{ran}P_1$ 单射，因为若 $P_1x=0$ 且 $P_0x=x$，有 $\|x\|=\|(P_0-P_1)x\|<\|x\|$ 与 $x$ 非零矛盾。交换两投影的角色，$P_0:\operatorname{ran}P_1\to\operatorname{ran}P_0$ 同样单射。只要原值域有限维，新值域也有限维且两者维数分别不超过对方，因此相等。

实际上在 $M\|E\|<1$ 下，也可以把 $sE$ 沿 $s\in[0,1]$ 连续加入，此时各个 $s$ 的预解范数统一不超过 $M/(1-M\|E\|)$，预解差公式给投影沿整条路径范数连续，并且在局部其范数差小于一；由局部秩不变和路径连通性，有限秩及其秩保持。这不要求直接比较端点的范数差已经小于一。直接的不等式仍有价值，因为它同时给出了投影距离的数量上界。

因此，一个位于预解集内的固定围道可用于研究整个有限重谱簇的稳定性。沿算子范数连续的扰动路径，只要围道始终位于预解集内，簇内的谱点可以移动或分裂，但围道谱投影的秩保持不变。定量估计要求给出整条围道上预解范数的统一上界。

进一步阅读：Dyatlov 与 Zworski, [Mathematical Theory of Scattering Resonances](https://math.mit.edu/~dyatlov/res/res_final.pdf) 附录 B、C 的算子谱与亚纯预解章节。此处讨论的只是紧算子的根空间及一般有界算子的围道投影。

## 习题

<div data-mb-exercise="ch58-ex01">

**58.1　Jordan 块的预解主部与根空间。** 设 $J=\begin{pmatrix}2&1\\0&2\end{pmatrix}$，并在额外空间上延拓为零算子。求 $z=2$ 附近的 Laurent 主部、Riesz 投影的秩、几何重数以及广义特征空间的维数。

</div>

<div data-mb-exercise="ch58-ex02">

**58.2　非正交 Riesz 投影的例子。** 取 $T=\begin{pmatrix}1&b\\0&2\end{pmatrix}$（$b\ne0$），围道只包围谱点一。计算该谱点的 Riesz 投影、值域与核，并验证它不是正交投影。

</div>

<div data-mb-exercise="ch58-ex03">

**58.3　谱簇的围道投影与代数重数。** 设 $T=\operatorname{diag}(1,2,2,4)$，取以二为中心、半径为 $1.1$ 的圆周。求 $P_\Gamma$ 的秩和相应谱点的代数重数之和；说明半径改为一时为何不满足定理 58.2。

</div>

<div data-mb-exercise="ch58-ex04">

**58.4　预解范数上界与扰动稳定性。** 假设已验证 $\Gamma$ 是半径 $1/2$ 的圆周且 $M\le4$，某扰动满足 $\|E\|\le1/100$。求定理 58.3 给出的投影差范数上界，并说明原投影秩为三时新投影的秩。

</div>

<div data-mb-exercise="ch58-ex05">

**58.5　Jordan 谱点的扰动分裂。** 在配标准欧氏范数的 $\mathbb C^2$ 上，设 $T=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，$E=\begin{pmatrix}0&0\\\epsilon&0\end{pmatrix}$，$\epsilon>0$。求原谱、扰动后谱及两者在以零为中心、半径固定的圆周内的总代数重数（$\epsilon$ 足够小时）。说明扰动后的谱移动距离与 $\sqrt{\epsilon}$ 同阶，而围道重数仍稳定。

</div>

[本章习题解答](SOLUTIONS.md#第五十八章)

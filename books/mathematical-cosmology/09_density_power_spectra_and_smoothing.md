# 第九章　把密度图抹平一点，哪一段波数会变得不重要

把宇宙模拟中的密度图分成很细的格子，会发现有的格子比周围高很多。但换一个大格，把附近许多小格平均以后，密度差经常就没那么显眼。前几章知道单个线性傅里叶模态如何随时间变；要讨论整幅图在不同尺度上有多不均匀，还要知道每一类模态贡献多少方差。本章先在一个有限周期盒里固定傅里叶归一化，再区分时间增长与改变平滑尺度对这些方差的作用。

## 9.1 周期盒里为什么不同波数的协方差会消失

取边长 $L>0$ 的周期盒，波矢集合为 $(2\pi/L)\mathbb Z^3$。密度偏差 $\delta(\mathbf x)$ 为实随机场，假设每个实现的空间平均为零，$\mathbb E\|\delta\|_{L^2}^2<\infty$，且它的分布对所有共动位置平移不变。记
$$
\delta_{\mathbf k}=L^{-3}\int_{[0,L]^3}
   \delta(\mathbf x)e^{-i\mathbf k\cdot\mathbf x}\,d^3\mathbf x,\qquad
P_L(\mathbf k)=L^3\mathbb E|\delta_{\mathbf k}|^2 .
\tag{9.1}
$$
$P_L$ 称盒中的功率谱。零均值要求 $\delta_{\mathbf0}=0$，实场要求 $\delta_{-\mathbf k}=\overline{\delta_{\mathbf k}}$。虽然 $\delta$ 无量纲，按此约定 $P_L$ 有体积单位，这个体积因子会在转到波数积分时抵消。

**命题 9.1（平移不变推出频域不相关）。** 若 $\mathbf k\ne\boldsymbol\ell$，则 $\mathbb E(\delta_{\mathbf k}\overline{\delta_{\boldsymbol\ell}})=0$；每个非零模态的均值也为零。这个结论不要求 $\delta$ 服从高斯分布，不等于各模态独立。

**证明。** 将场改为 $\delta(\mathbf x+\mathbf s)$，其第 $\mathbf k$ 个系数按换元乘 $e^{i\mathbf k\cdot\mathbf s}$。分布不变，所以 $\mathbb E\delta_{\mathbf k}$ 同时等于该均值乘此因子。若 $\mathbf k\ne0$，可选 $\mathbf s$ 使因子不为 $1$，迫使均值为零。对混合期望，平移后乘 $e^{i(\mathbf k-\boldsymbol\ell)\cdot\mathbf s}$，在两个波矢不同时同理得零。实场的正负波矢虽由共轭完全联系，但这并不违反这里的结论：命题使用的混合矩本来就对第二个系数取了共轭。

若一批非零模态都处于同一个线性、无压近似的有效区间，且只选纯增长支，第六至八章给每个模式
$$
\delta_{\mathbf k}(a)=\frac{D_+(a)}{D_+(a_{\rm ref})}\delta_{\mathbf k}(a_{\rm ref}),
\qquad
P_L(\mathbf k,a)=\left(\frac{D_+(a)}{D_+(a_{\rm ref})}\right)^2
P_L(\mathbf k,a_{\rm ref}).
\tag{9.2}
$$
因此同一批模式的振幅乘一个公共因子，功率则乘它的平方。式 (9.2) 不是对所有尺度、所有时代都成立的断言；若初值同时含衰减支，或者不同波矢有不同的动力学响应，就不能把一个公共倍数提出去。

## 9.2 先作平均，再计算方差

取实值平滑窗 $w_R$，假设它在盒上平方可积、积分为 $1$，其中 $R$ 表示共动平滑尺度。定义 $\delta_R(\mathbf x)=\int w_R(\mathbf y)\delta(\mathbf x-\mathbf y)\,d^3\mathbf y$，并记
$$
\mathcal W_R(\mathbf k)=\int w_R(\mathbf y)e^{-i\mathbf k\cdot\mathbf y}\,d^3\mathbf y .
$$
这个窗倍率没有再除以 $L^3$，因此常数模式的倍率正好为 $\mathcal W_R(\mathbf0)=1$。卷积的第 $\mathbf k$ 个系数为 $\mathcal W_R(\mathbf k)\delta_{\mathbf k}$。由命题 9.1，方差的交叉项消失，给出
$$
\mathbb E|\delta_R(\mathbf x)|^2
=L^{-3}\sum_{\mathbf k\ne0}P_L(\mathbf k)|\mathcal W_R(\mathbf k)|^2 .
\tag{9.3}
$$
可以先对有限傅里叶截断使用不相关，再用 Parseval 和 $\mathbb E\|\delta\|_{L^2}^2<\infty$ 过极限；逐点平滑通过与 $w_R$ 的 Cauchy–Schwarz 估计在均方下连续，而 $\mathcal W_R$ 有界，所以两边极限都存在。若希望算相隔 $\mathbf r$ 的两点相关，因实场可对第二个值取复共轭，只需在式 (9.3) 的求和项乘 $e^{-i\mathbf k\cdot\mathbf r}$；正负波矢配对使结果为实数。

以标准差 $R>0$ 的三维高斯核作周期化得到 $w_R$。将盒内积分与周期化的平移和合成 $\mathbb R^3$ 上的高斯 Fourier 积分，就有 $\mathcal W_R(\mathbf k)=e^{-R^2|\mathbf k|^2/2}$。因此方差按 $e^{-R^2|\mathbf k|^2}$ 加权；若至少一个非零波矢的功率为正，增加 $R$ 后，求和中每个正项都严格变小，方差严格降低。这是高斯窗的性质，不是说所有窗口的波数倍率都在每处严格单调。对光滑后的密度场讨论峰统计的数学建模可参阅 [Bardeen 等人的原始论文](https://articles.adsabs.harvard.edu/pdf/1986ApJ...304...15B#page=2)；本章不把选用的窗本身当作某个真实的天体演化过程。

## 9.3 连续波数模型与幂律算例

在大盒的连续波数模型中，按式 (9.1) 的规范，用 $d^3\mathbf k/(2\pi)^3$ 替代 $L^{-3}\sum_{\mathbf k}$：网格间距为 $2\pi/L$，所以这是通常的 Riemann 权重。在谱密度光滑且有紧支撑时，该替换可由 Riemann 和直接证明。以下把它作为连续谱模型使用；对不紧支撑的幂律须另检验积分收敛，不能把任意序列的谱自动当成可积极限。

若谱密度各向同性，即 $P(\mathbf k)=P(k)$ 只依赖 $k=|\mathbf k|$，高斯窗下的方差为
$$
\sigma_R^2=\frac{1}{2\pi^2}\int_0^\infty k^2 P(k)e^{-R^2 k^2}\,dk .
\tag{9.4}
$$
$4\pi k^2\,dk$ 的球壳体积因子意味着横轴取 $\log k$ 时，在平滑前每个对数区间的权重写成 $\Delta^2(k)=k^3P(k)/(2\pi^2)$，而不是 $P(k)$ 自身。若算两点相关，角向平均把上式的积分核多乘 $\sin(kr)/(kr)$，其中 $r=|\mathbf r|$；这由 $\frac12\int_{-1}^1e^{-ikr u}du$ 得到，$r=0$ 时该因子按极限取 $1$。

取理想谱 $P(k)=A k^n,\ A>0$。当 $R>0$，高波数端由高斯压住，低波数端可积当且仅当 $n>-3$。在这一范围，令 $u=R^2 k^2$，可核算出
$$
\sigma_R^2=\frac{A\,\Gamma((n+3)/2)}{4\pi^2 R^{n+3}} .
\tag{9.5}
$$
这里先平滑后才谈点上的方差。若一直把这个幂律延至任意高波数，不平滑的方差在 $n>-3$ 时会在高端发散；若 $n=-3$，即使有高斯窗，低端仍发生对数发散。有限周期盒自带最小的非零波数，会遮住连续模型的低端问题，不能不检查边界就把两种口径视为等价。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在盒中取 $\delta(\mathbf x)=A\cos(\mathbf k_0\cdot\mathbf x+\Theta)$，其中 $\mathbf k_0\ne0$ 是允许波矢，$\Theta$ 在 $[0,2\pi)$ 上均匀。核对平移不变，求两个非零波矢的功率以及按高斯窗平滑后的方差。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 若某模态同时有增长和衰减分量，写 $\delta_{\mathbf k}(a)=D_+(a)U_{\mathbf k}+D_-(a)V_{\mathbf k}$，求其功率。给一组在纯尘埃模型中 $a=1$ 时完全抵消、在 $a\ne1$ 时一般不抵消的系数，说明式 (9.2) 为什么不适用。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 在连续模型取 $P(k)=A e^{-b^2k^2}$（$A,b>0$）。求用高斯窗平滑后的方差和两点相关，并给出 $R=b$ 时与不另平滑的方差之比。可用一维 Gaussian Fourier 积分分别计算每个坐标。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 对理想幂律，分别取 $n=-2$ 和 $n=1$，问将平滑尺度加倍时方差和均方根各乘多少。若把指数改成 $n=-3$，哪一端的波数导致方差无穷，增大任意有限的 $R$ 能否解决？

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 先以半径 $R_1$、再以半径 $R_2$ 的高斯窗平滑，求等效的单次半径。证明它可与共同的线性增长因子交换顺序。若各波矢有不同的确定增长因子，交换顺序是否仍可行，方差能否仍用同一个共同倍率表示？

</div>

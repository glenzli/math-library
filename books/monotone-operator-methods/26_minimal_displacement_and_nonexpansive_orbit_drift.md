# 第二十六章　没有不动点时，迭代仍会走出哪一个确定的平均方向

前面各章的收缩映射、近端步和分裂算法多半从存在解的情形出发：希望迭代逐渐停止，或者通过误差估计恢复某个不动点。但有时问题本来就不相容，映射在每个位置都留下非零残差，无论再做多少次迭代也不能找到真正的不动点。这时方向和速度仍可能具有稳定的数学结构。例如一个平移映射不可能停下，却每一步都向同一个方向移动；一般非扩张映射的局部位移则可能不停变化。本章首先证明其全部位移的闭包是凸集，然后从该凸集的最近原点向量读出长期平均漂移；对于牢固非扩张映射还能进一步恢复单步位移的极限。

## 26.1 把迭代残差组成一个几何集合

设 $H$ 为实 Hilbert 空间，$T:H\to H$ 非扩张，即
$$
 \|Tx-Ty\|\le\|x-y\|\qquad(x,y\in H).
$$
定义位移算子 $D=I-T$ 和位移值域
$$
 \mathcal D=\{x-Tx:x\in H\},\qquad
 C=\overline{\mathcal D}.
$$
这里取范数闭包，$\mathcal D$ 本身未必闭。符号约定用当前点减下一点，因此实际迭代位移的方向为 $-D(x)$。如果 $0\in\mathcal D$，就存在不动点；若仅 $0\in C$，则残差可以任意小，却未必有精确不动点。

非扩张性给出一个单调性：
$$
 \begin{aligned}
 \langle D(x)-D(y),x-y\rangle
 &=\|x-y\|^2-\langle Tx-Ty,x-y\rangle\\
 &\ge0 .
 \end{aligned}
$$
下一个命题用它控制刚性正则化下的值域。

**命题 26.1（位移闭值域的凸性）。** 对任意定义在全部 Hilbert 空间上的非扩张映射 $T$，集合 $C$ 是非空闭凸集。

**证明。** 取 $\epsilon>0$ 和任意 $q\in H$。方程
$$
 D(x_\epsilon)+\epsilon x_\epsilon=q
$$
等价于
$$
 x_\epsilon=\frac{Tx_\epsilon+q}{1+\epsilon}.
$$
右侧关于未知点的 Lipschitz 常数至多 $1/(1+\epsilon)<1$，故由 Banach 不动点定理存在唯一解。

现在设 $q$ 属于 $\mathcal D$ 的凸包，故有有限个点 $x_1,\ldots,x_m$ 与权 $\theta_i\ge0$、$\sum_i\theta_i=1$，满足
$$
 q=\sum_i\theta_i D(x_i),\qquad
 \bar x=\sum_i\theta_i x_i.
$$
利用 $D$ 的单调性，
$$
 0\le\sum_i\theta_i\langle D(x_\epsilon)-D(x_i),x_\epsilon-x_i\rangle.
$$
代入 $D(x_\epsilon)=q-\epsilon x_\epsilon$，关于
$\langle q-\sum_i\theta_iD(x_i),x_\epsilon\rangle$ 的项恰好抵消，于是
$$
 \epsilon\|x_\epsilon\|^2
 \le\epsilon\langle x_\epsilon,\bar x\rangle
       -\sum_i\theta_i\langle q-D(x_i),x_i\rangle
 \le\epsilon\|x_\epsilon\|\,\|\bar x\|+K,
$$
其中 $K=\left|\sum_i\theta_i\langle q-D(x_i),x_i\rangle\right|$ 与 $\epsilon$ 无关。令 $r_\epsilon=\epsilon\|x_\epsilon\|$，整个不等式再乘以 $\epsilon$ 给
$$
 r_\epsilon^2\le \epsilon\|\bar x\|r_\epsilon+\epsilon K.
$$
二次不等式蕴含 $r_\epsilon\to0$ 当 $\epsilon\downarrow0$。因此 $D(x_\epsilon)=q-\epsilon x_\epsilon\to q$，所以每个有限凸组合 $q$ 都属于 $\overline{\mathcal D}$。由闭性得到 $\overline{\operatorname{conv}\mathcal D}\subset\overline{\mathcal D}$，反向包含显然成立，恰好说明 $C$ 等于一个闭凸集。它非空，因为 $D$ 在所有 $H$ 上定义。证毕。

**定义 26.2（最小位移向量）。** 由命题 26.1 可在闭凸集 $C$ 上作正交投影，定义
$$
 v=P_C(0),\qquad
 \|v\|=\inf_{x\in H}\|x-Tx\|.
$$
投影的变分不等式给出
$$
 \langle v,d-v\rangle\ge0\qquad(d\in C).
$$
特别地，展开平方得到
$$
 \|d-v\|^2\le\|d\|^2-\|v\|^2\qquad(d\in C).
$$
这条公式把仅仅知道范数趋于最小值的结论变成了向量本身依范数收敛的结论。

## 26.2 长期平均漂移与初始点无关

给定任意初值 $x_0=x$，定义 $x_n=T^nx$，其中 $T^n$ 表示 $n$ 次复合。单步位移 $x_n-x_{n+1}$ 可能因位置不同而改变，但总位移的平均恰是这些值域元素的凸组合。

**定理 26.3（非扩张轨道的平均漂移）。** 对任意非扩张 $T:H\to H$ 及其最小位移向量 $v$，每个初值 $x$ 均满足
$$
 \frac{x-T^nx}{n}\longrightarrow v
 \quad\text{在 }H\text{ 的范数中}.
$$
等价地 $T^nx/n\to-v$，所以当 $v\ne0$ 时，轨道以确定方向线性逃离。

**证明。** 对任意 $n\ge1$，
$$
 d_n=\frac{x-T^nx}{n}
 =\frac1n\sum_{j=0}^{n-1}(T^jx-T^{j+1}x)\in C.
$$
因此 $\|d_n\|\ge\|v\|$。对于另一个初值 $y$，由于复合仍非扩张，
$$
 \|T^nx-T^ny\|\le\|x-y\|,
 \qquad
 \|T^jy-T^{j+1}y\|\le\|y-Ty\|.
$$
沿 $y$ 的轨道求和再用三角不等式，得到
$$
 \|x-T^nx\|
 \le2\|x-y\|+\|y-T^ny\|
 \le2\|x-y\|+n\|y-Ty\|.
$$
除以 $n$ 取上极限，再对全部 $y$ 取下确界，得到
$$
 \limsup_{n\to\infty}\|d_n\|
 \le\inf_y\|y-Ty\|=\|v\|.
$$
结合下界即有 $\|d_n\|\to\|v\|$。将 $d_n\in C$ 代入定义 26.2 的平方估计，即得 $\|d_n-v\|\to0$。最后 $x/n\to0$，因此两个极限等价。证毕。

这个结果只有在 $v\ne0$ 时立即排除有界轨道；$v=0$ 只说明轨道平均速度趋于零，并不蕴含轨道有界，更不自动产生不动点。

例如 $T(x)=x-b$ 是与位置无关的平移，$D(x)=b$、$v=b$，轨道恰好是 $T^nx=x-nb$；定理给出的平均并不是一个近似。另一个极端是 $T(x)=-x$，它有不动点零，具有平均位移趋零的性质，但非零初始点的单步位移符号往复变化。

## 26.3 牢固非扩张使单步位移也趋同

若 $T$ 牢固非扩张，即
$$
 \|Tx-Ty\|^2\le\langle Tx-Ty,x-y\rangle ,
$$
则将 $x-y$ 拆为 $(Tx-Ty)+(Dx-Dy)$ 后，等价地有
$$
 \|Tx-Ty\|^2+\|Dx-Dy\|^2\le\|x-y\|^2 .
$$
相较普通非扩张，更强的第二项正是两个点的位移差。近端映射、闭凸集投影以及平均反射产生的 Douglas–Rachford 映射都属于这一类。

**定理 26.4（牢固非扩张的单步极限）。** 若 $T$ 牢固非扩张且在全部 $H$ 上定义，那么
$$
 D(T^nx)=T^nx-T^{n+1}x\longrightarrow v
 \qquad(n\to\infty)
$$
在范数中成立，不要求 $T$ 存在不动点。另外对于任意两个初值 $x,y$，
$$
 \sum_{n=0}^\infty\|D(T^nx)-D(T^ny)\|^2\le\|x-y\|^2 .
$$

**证明。** 将牢固非扩张不等式用于 $T^n x,T^n y$，得到
$$
 \|D(T^nx)-D(T^ny)\|^2
 \le\|T^nx-T^ny\|^2-\|T^{n+1}x-T^{n+1}y\|^2.
$$
求和时右端望远镜抵消，给出整个级数的上界；特别地两个轨道的单步位移差趋于零。普通非扩张性又保证
$$
 \|D(T^{n+1}y)\|
 =\|T^{n+1}y-T^{n+2}y\|
 \le\|T^ny-T^{n+1}y\|\le\|Dy\|.
$$
因此对于固定的初值 $x$，
$$
 \limsup_n\|D(T^nx)\|\le\|Dy\|\qquad(y\in H).
$$
取下确界便得上极限至多 $\|v\|$；每一个位移本身在 $C$ 中，所以范数至少是 $\|v\|$。由定义 26.2 的平方不等式，最终得到 $D(T^nx)\to v$。证毕。

如果将牢固非扩张替换为普通非扩张，前面第二项的能量未必存在，不能从平均漂移结论直接推出单步极限。$T=-I$ 的反例已表明这一点。

## 26.4 零平均速度不是精确相容性的证书

**命题 26.5。** 存在实直线上的牢固非扩张映射，最小位移向量为零，但没有不动点，且从任意初值出发其轨道都趋于正无穷。

**证明。** 取
$$
 T(x)=x+\frac1{1+e^x}.
$$
其导数为
$$
 T'(x)=1-\frac{e^x}{(1+e^x)^2}\in[3/4,1).
$$
因而对于 $x>y$，有 $0\le Tx-Ty\le x-y$，两端乘以非负的 $Tx-Ty$ 就得到牢固非扩张不等式。另一方面 $T(x)>x$ 对每个实数成立，故没有不动点。其位移 $D(x)=-1/(1+e^x)$ 取值于 $(-1,0)$，闭包包含零，故 $v=0$。

对任意初值，$x_{n+1}=T(x_n)>x_n$，序列严格递增。若序列有有限上界，则收敛于有限实数 $\ell$，连续性会给 $T(\ell)=\ell$，矛盾。因此 $x_n\to+\infty$。虽然状态会逃逸，每步位移确实趋于零，与定理 26.4 一致。证毕。

还能量化这个例子的逃逸速度。置 $z_n=e^{x_n}$，则
$$
 z_{n+1}-z_n=z_n\left(e^{1/(1+z_n)}-1\right)\to1,
$$
因为 $z_n\to\infty$，且 $(e^u-1)/u\to1$ 当 $u\to0$。从差分求和并用 Cesàro 平均，得到 $z_n/n\to1$，即 $x_n-\log n\to0$。因此长期速度为零的轨道依然可能无界，只是逃逸量比线性时间小。

后续对无交闭凸集的 Douglas–Rachford 迭代会用到这个区别：集合确实不相交时，最小位移可能为正，也可能因两集合距离的下确界为零却未取到而等于零。停不下来和有没有最小间隙之间，需要通过精确的几何条件连接。

延伸阅读：A. Pazy, [Asymptotic behavior of contractions in Hilbert space](https://doi.org/10.1007/BF02771588), *Israel Journal of Mathematics*, 9 (1971), 235–240；关于固定点不存在时更细的有限维行为，可参见研究 [On a result of Pazy concerning the asymptotic behaviour of nonexpansive mappings](https://arxiv.org/abs/1505.04129)。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1** 在 Hilbert 空间取平移映射 $T(x)=x-b$。证明它牢固非扩张，求 $v$、$T^n x$ 及平均和单步位移；何时存在不动点？

</div>

<div data-mb-exercise="ch26-ex02">

**26.2** 令 $T=-I$。证明它非扩张（非零空间中不牢固非扩张），求最小位移向量，计算非零初值的平均位移和单步位移极限情形。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3** 对 $T(x)=\alpha x+b$，其中 $0\le\alpha<1$，求其不动点、轨道及位移向量，证明它牢固非扩张。若改为 $\alpha=1$，结论如何变化？

</div>

<div data-mb-exercise="ch26-ex04">

**26.4** 设 $S$ 是非空闭凸集，$T=P_S$。求最小位移向量、两轨道位移差的全部非零项（若有），并核验定理 26.4 的级数界。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5** 对命题 26.5 的 $T(x)=x+1/(1+e^x)$，证明 $e^{x_{n+1}}-e^{x_n}\to1$，进而证明 $x_n-\log n\to0$。说明残差趋零为何不蕴含状态收敛到实际不动点。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)

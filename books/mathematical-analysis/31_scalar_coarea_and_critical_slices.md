# 第三十一章　标量 Lipschitz 余面积公式与临界切片

余面积公式将标量函数各等值集的测度对函数值积分，与定义域上以梯度模为权的积分联系起来。在光滑正则点附近，可通过局部坐标换元理解这一关系；一般 Lipschitz 函数的不可微点和零梯度点则需要独立处理。本章先证明异常点集在几乎处处的等值切片上具有零测度，再借助面积公式建立标量余面积公式。

## 31.1　异常点集的切片零测性

令整数 $n\ge2$，$U\subset\mathbb R^n$ 为开集，$u:U\to\mathbb R$ 为 $L$-Lipschitz 函数。对 $E\subset U$，记 $E_t=E\cap u^{-1}(\{t\})$。以下采用第三十章规定的归一化 Hausdorff 完备测度；在证明零测性时可先使用其外测度，不需要预先证明所有切片可测。切片的测度采用归一化的 $\mathcal H^{n-1}$，切片本身未必是光滑曲面。

**引理 31.1（异常点集的切片零测性）。** 若 $E$ 是勒贝格零测集，或由 $u$ 的可微而 $\nabla u=0$ 的点组成，则
$\mathcal H^{n-1}(E_t)=0$ 对几乎所有 $t$ 成立。

**证明。** 先讨论 $E$ 有界的情形，再取可数并处理一般情形。若 $E$ 为零测集，对于任何小尺度 $\delta$，用以 $E$ 中点为中心的球 $B_{r_i}(x_i)$ 覆盖，$r_i<\delta$，且 $\sum_i r_i^n$ 可以任意小。这可由勒贝格零测集的可数小立方体覆盖取得：先使覆盖立方体的总 $n$ 维体积任意小、边长充分小；从每个与 $E$ 相交的立方体中选一点为中心，以略大于该立方体直径的半径覆盖，球半径的 $n$ 次幂和仍至多为原体积和的一个维数常数倍。球内 $E$ 上的函数值属于以 $u(x_i)$ 为中心、长 $2Lr_i$ 的闭区间 $I_i$（当 $L=0$ 时为单点）。每个固定 $t$ 的切片用满足 $t\in I_i$ 的那些球覆盖，得到直径限制为 $2\delta$ 时的 Hausdorff 外测度近似量的上界
$$
                    A_\delta(t)=C_n\sum_i r_i^{n-1}1_{I_i}(t).
$$
它是可测函数，且积分不超过 $C_n L\sum_i r_i^n$。取一列 $\delta_k\downarrow0$ 的覆盖，使 $\sum_i r_{k,i}^n\to0$。对每个固定 $t$，相应尺度的外测度近似量单调趋于 Hausdorff 外测度，且第 $k$ 个近似量至多为 $A_{\delta_k}(t)$，故切片外测度不超过 $\liminf_k A_{\delta_k}(t)$。由 Fatou 引理知后者的非负积分为零，从而该切片外测度对几乎所有 $t$ 为零。

若 $E$ 由梯度零的可微点组成，对每个 $\varepsilon>0$，可以在每个中心选择任意小的 $0<r<\min(\delta,1)$，使 $B_{5r}(x)\subset U$ 且 $|u(y)-u(x)|\le5\varepsilon r$ 对 $y\in B_{5r}(x)$ 成立。选取互不相交的小球，使其五倍扩大球覆盖 $E$，如上一章的降秩证明；由于选取的小球彼此不交且位于一个统一有界区域内，$\sum_i r_i^n$ 有一个与 $\delta,\varepsilon$ 无关的上界。对五倍扩大球建立相应的覆盖估计：取以 $u(x_i)$ 为中心、长 $10\varepsilon r_i$ 的闭区间 $I_i$，则切片在 $10\delta$ 尺度下的外测度近似量不超过 $A_\delta(t)=C_n\sum_i r_i^{n-1}\mathbf1_{I_i}(t)$；所以 $\int A_\delta\le C_n\varepsilon\sum_i r_i^n\le C\varepsilon$。令 $\delta_k\downarrow0$，如前取 $B_\varepsilon(t)=\liminf_k A_{\delta_k}(t)$，它是切片外测度的可测上界，且由 Fatou 引理 $\int B_\varepsilon\le C\varepsilon$。再取 $\varepsilon_j\downarrow0$，令 $B=\inf_j B_{\varepsilon_j}$；它仍是可测非负上界，且 $\int B\le\inf_j C\varepsilon_j=0$。故切片外测度只可能在零测函数值集上非零。对无界 $E$，用递增有界部分覆盖 $E$，将其各自的例外零测函数值集取可数并，并用外测度的可数次可加性恢复结论。$\square$

上述引理并非 Sard 定理：它不要求临界值集为零测集，而只说明在几乎每个函数值处，临界点的切片具有零 $(n-1)$ 维测度。例如，函数在正体积区域上恒定时，该区域仅对应一个函数值，不对沿函数值的勒贝格积分产生贡献。

## 31.2　梯度非零部分的单射分片与面积倍率

由第三十章引理 30.2 证明中的可测性结论，$u$ 的可微点集和其导数均可作 Borel 表示。在 $\partial_j u(x)\ne0$ 的可微点，考虑映射 $F(x)=(\widehat x_j,u(x))$，其中 $\widehat x_j$ 是删掉 $x_j$ 后的坐标。它的雅可比是 $|\partial_j u(x)|$。按首个非零偏导的坐标编号将梯度非零的可微点划分为互不相交的 Borel 集，再对相应 $F$ 应用上一章引理 30.2，得到可数个互不相交的 Borel 片 $E_i$，每片上 $F_i$ 双 Lipschitz。令 $D_i=F_i(E_i)$。由于 $F_i|_{E_i}$ 及其逆有 Lipschitz 界，可将其连续延拓到 $\overline{E_i}$（在整个欧氏空间取闭包）；沿柯西列取极限得到延拓，并保持双向 Lipschitz 界。延拓的像为闭集：像中的收敛列对应定义域闭集中的柯西列，极限仍在闭集内。因此延拓是闭集间的同胚，$E_i$ 的像 $D_i$ 为 Borel 集，且存在连续逆映射 $x_i:D_i\to E_i$。逆映射由 $y$ 的各坐标及第 $j$ 个坐标的值 $g_i(y,t)$ 组成。由第二十六章实值 Lipschitz 延拓定理，可将第 $j$ 坐标函数 $g_i$ 延拓到全 $\mathbb R^n$，不要求 $D_i$ 为开集。以下省略空分片。

**引理 31.2（图形切片的面积倍率）。** 对几乎每个 $(y,t)\in D_i$，取 $x=x_i(y,t)$，有
$$
        \sqrt{1+|\nabla_y g_i(y,t)|^2}
                       =\frac{|\nabla u(x)|}{|\partial_j u(x)|}.
 \tag{31.1}
$$

**证明。** 设 $s=(y,t)=F_i(x)$；这里 $DF_i(x)$ 指定义在 $U$ 上的对应映射 $F$ 在 $x$ 处的微分，且 $\partial_j u(x)\ne0$ 保证该矩阵可逆。因为逆在片上 Lipschitz，若 $s'\in D_i$ 趋向 $s$，逆点 $x'$ 满足 $|x'-x|\le M|s'-s|$。利用 $F$ 在 $x$ 处可微并反解
$$
 s'-s=DF_i(x)(x'-x)+o(|x'-x|)
 \quad\Longrightarrow\quad
 x'-x=DF_i(x)^{-1}(s'-s)+o(|s'-s|).
$$
该等式首先给出沿 $D_i$ 的一阶近似。在 $D_i$ 的勒贝格密度点 $s$，若延拓的 $g_i$ 可微，其微分只能等于 $DF_i(x)^{-1}$ 的第 $j$ 行。具体地，对任意单位向量 $v$ 及每个 $k\ge1$，取 $r_k\downarrow0$ 充分小，使 $D_i$ 在球 $B_{2r_k}(s)$ 内的补集测度严格小于半径 $r_k/(k+1)$ 的球体积。由密度点条件这样的 $r_k$ 存在。因为 $B(s+r_kv,r_k/(k+1))\subseteq B_{2r_k}(s)$，该小球中存在 $s_k\in D_i$，且 $(s_k-s)/r_k\to v$。分别应用 $D_i$ 上的线性近似与 $g_i$ 在 $s$ 的微分公式，再除以 $r_k$ 取极限，得两个线性映射在 $v$ 上的值相等。任意单位 $v$ 均可这样选取序列，故两个线性映射相同。由勒贝格密度定理（对示性函数应用《傅里叶与调和分析》[第十章推论 10.2](../fourier-and-harmonic-analysis/10_ball_maximal_functions_and_fractional_integrals.md)）及 Rademacher 定理，这些点在 $D_i$ 中具有满测度。最后取输入增量 $(h,0)$，由逆矩阵 $DF_i(x)^{-1}$ 的定义，输出增量在其余 $n-1$ 个坐标为 $h$，第 $j$ 个坐标为 $\nabla_y g_i\cdot h$；其代入 $Du(x)$ 后等于零。故对任意 $h$ 有 $\nabla_{\widehat x_j}u\cdot h+\partial_j u\,\nabla_y g_i\cdot h=0$，得到
$\nabla_y g_i=-\nabla_{\widehat x_j}u/\partial_j u$，代入即得 (31.1)。$\square$

此处不使用开邻域上的逆函数定理，而依赖于分片上的逆映射 Lipschitz 性、原映射的微分及密度点处对微分的唯一性判定。

## 31.3　标量余面积公式

**定理 31.3（Lipschitz 标量余面积公式）。** 若 $w:U\to[0,\infty]$ 是 Borel 函数，则
$$
       \int_U w(x)|\nabla u(x)|\,dx
          =\int_{\mathbb R}\left(
             \int_{u^{-1}(\{t\})} w(x)\,d\mathcal H^{n-1}(x)
                           \right)dt .
 \tag{31.2}
$$
在不可微点将 $|\nabla u|$ 规定为零，采用 $0\cdot\infty=\infty\cdot0=0$ 的非负积分约定。右侧内层积分关于 $t$ 对完备的勒贝格测度可测。

**证明。** 先在单射片 $E_i$ 上，将 Borel 权重取为 $w|\nabla u|/|\partial_j u|$（分母严格正），由[面积公式](30_lipschitz_area_formula_and_rank_loss.md) 对 $x\mapsto(y,t)$ 作带权换元：
$$
 \int_{E_i} w(x)|\nabla u(x)|\,dx
   =\int_{D_i} w(x_i(y,t))\,
             \frac{|\nabla u(x_i(y,t))|}{|\partial_j u(x_i(y,t))|}\,dy\,dt .
$$
由于 $D_i$ 为 Borel 集，$x_i$ 连续，且所用梯度与权重均 Borel 可测，将右侧被积函数在 $D_i$ 外规定为零即为非负 Borel 函数，故 Tonelli 定理可用。对每个 $t$，固定 $t$ 的 $g_i$ 是关于 $y$ 的 Lipschitz 函数，其图形以 Borel 集 $(D_i)_t\subset\mathbb R^{n-1}$ 为参数。由 Fubini 定理，对几乎每个 $t$，全变量的微分及 (31.1) 在 $(D_i)_t$ 中几乎处处成立；在这样的点，全变量微分限制到 $y$ 方向即为切片微分。图形映射的 Gram 矩阵是 $I+\nabla_y g_i(\nabla_y g_i)^\top$（梯度写成列向量）。该秩一修正矩阵沿梯度方向的特征值为 $1+|\nabla_y g_i|^2$，在其正交补上为 $1$（梯度零时为单位阵），故其雅可比为 (31.1) 左侧。再对从 $\mathbb R^{n-1}$ 映入 $\mathbb R^n$ 的图形映射应用面积公式，便将 $dy$ 的内层积分恰好换成 $E_i\cap u^{-1}(\{t\})$ 上的 $\mathcal H^{n-1}$ 积分。图形映射对 $y$ 为单射，且 $E_i\cap u^{-1}(\{t\})$ 恰是 $(D_i)_t$ 的图形，故面积公式的原像重数为一。上述切片积分对几乎每个 $t$ 等于 Tonelli 内层 Borel 函数的积分。

最后对所有不交片求和；剩下的不可微点、梯度零点在左边没有贡献，在右边由引理 31.1 也对几乎所有 $t$ 没有贡献。故在同一个满测度的函数值集合上，各片积分可直接相加，再由对非负函数的单调收敛得到公式。对其余零测函数值点，全部切片积分仍有定义（切片 Borel，权重 Borel），且任意取值不影响勒贝格完备测度下的可测性与积分。这里证明的是 $n\ge2$；当 $n=1$ 时，以 $\mathcal H^0$ 为计数测度的对应结论直接是上一章 $m=N=1$ 的面积公式。$\square$

若需要计算由函数值确定的某一子集的体积，可在梯度非零的部分以 $1/|\nabla u|$ 为权重应用余面积公式。零梯度部分的体积推前必须单独处理；特别地，若函数在正体积区域上恒定，该区域对应一个原子，不能通过除以零梯度确定其体积。积分几何的早期原始来源可参看 [Federer 的论文](https://doi.org/10.2307/1990870)。

## 习题

<div data-mb-exercise="ch31-ex01">

**习题 31.1（线性高度函数的余面积公式）。** 取 $u(x)=a\cdot x$、$a\in\mathbb R^n\setminus\{0\}$。用旋转坐标和 Fubini 直接核对 (31.2)，指出向法线方向移动距离 $ds$ 对应的函数值的变化量。

</div>

<div data-mb-exercise="ch31-ex02">

**习题 31.2（球面测度的余面积计算）。** 对 $u(x)=|x|$，用余面积公式和球体积 $|B_R|=\omega_n R^n$ 算出半径为 $r>0$ 的球面的 $\mathcal H^{n-1}$ 测度。说明怎样把几乎处处的答案提升到所有 $r>0$。

</div>

<div data-mb-exercise="ch31-ex03">

**习题 31.3（乘积函数的带权等值切片）。** 在 $U=(1,2)\times(0,1)$ 取 $u(x,y)=xy$、$w(x,y)=x/\sqrt{x^2+y^2}$。分别计算 (31.2) 的左边和各函数值对应切片的带权积分，并核对右侧积分。

</div>

<div data-mb-exercise="ch31-ex04">

**习题 31.4（常值区域的切片测度）。** 在 $U=(-1,1)\times(0,1)^{n-1}$ 取 $u(x)=\max(x_1,0)$。列出所有函数值处的切片测度（允许取无穷），并直接核对 (31.2) 在 $w=1$ 时对常值区域的处理。

</div>

<div data-mb-exercise="ch31-ex05">

**习题 31.5（梯度非零部分体积推前的密度）。** 令 $R\subset U$ 为 $u$ 可微且 $|\nabla u|>0$ 的 Borel 点集，定义 $\nu(A)=|R\cap u^{-1}(A)|$，其中 $A\subset\mathbb R$ 为 Borel 集。求 $\nu$ 关于勒贝格测度的密度。再说明把 $R$ 换成整个 $U$ 时为什么不一定仍然绝对连续。

</div>

[本章习题解答](SOLUTIONS.md#第三十一章)

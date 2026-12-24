# 第三十一章　一层层量山坡：标量余面积与临界切片

如果只知道一座山每个点的高度，就可以沿同一高度把山坡切成许多轮廓；但把轮廓的长度按高度相加，读出的并不是地面面积本身。陡坡在同样的地面距离内跨过更多高度，所以应当给它更大的权。光滑且梯度不为零时，这接近一次普通换元；真正难的是坡上有不光滑点或平台，不能把它们一概当作普通曲面，也不能假设所有临界高度都消失。

## 31.1 读不到坡度的点，几乎所有切片都没有相应面积

令 $n\ge2$，$U\subset\mathbb R^n$ 开，$u:U\to\mathbb R$ 为 $L$-Lipschitz 函数。记 $E_t=E\cap u^{-1}(\{t\})$。切片用归一化的 $\mathcal H^{n-1}$，未必本身就是一张光滑曲面。

**引理 31.1（异常部分在几乎每个高度都无面积）。** 若 $E$ 是 Lebesgue 零测集，或由 $u$ 的可微而 $\nabla u=0$ 的点组成，则
$\mathcal H^{n-1}(E_t)=0$ 对几乎所有 $t$ 成立。

**证明。** 可以限制 $E$ 有界，再用可数并恢复一般情况。若 $E$ 为零测集，对于任何小尺度 $\delta$，用以 $E$ 中点为中心的球 $B_{r_i}(x_i)$ 覆盖，$r_i<\delta$，且 $\sum_i r_i^n$ 可以任意小。球内 $E$ 上的高度落在以 $u(x_i)$ 为中心、长 $2Lr_i$ 的区间 $I_i$。每个固定 $t$ 的切片用满足 $t\in I_i$ 的那些球覆盖，得到尺度 $2\delta$ 下的 Hausdorff 成本上界
$$
                    A_\delta(t)=C_n\sum_i r_i^{n-1}1_{I_i}(t).
$$
它是可测函数，且积分不超过 $C_n L\sum_i r_i^n$。取一列尺度及总成本均趋零的覆盖，由尺度成本趋于 Hausdorff 测度，切片面积由 $\liminf A_\delta(t)$ 上界；Fatou 引理使这个上界的积分为零。

若 $E$ 由梯度零的可微点组成，对每个 $\varepsilon>0$，可以在每个中心选择任意小的半径，使 $B_{5r}(x)\subset U$ 且 $|u(y)-u(x)|\le5\varepsilon r$ 对 $y\in B_{5r}(x)$ 成立。选互不交的小球而用五倍球覆盖 $E$，如上一章的降秩证明；此时 $\sum_i r_i^n$ 有一个与尺度无关的界。选五倍球的成本上界，高度区间长度至多 $10\varepsilon r_i$；所以 $\int A_\delta\le C\varepsilon$。令尺度趋零，得到一个上界函数，其积分至多 $C\varepsilon$；再对一列 $\varepsilon\downarrow0$ 取这些可测上界的下确界，切片面积只能在零测高度集上非零。$\square$

这不是 Sard 定理：证明不需要临界值集合为零测，只需要在几乎每个高度，临界点所占的该维数面积为零。整张平台落在单个高度，本来也不该给高度积分加入一段正长度。

## 31.2 把高度选作一个坐标

在 $\partial_j u(x)\ne0$ 的可微点，考虑映射 $F(x)=(\widehat x_j,u(x))$，其中 $\widehat x_j$ 是删掉 $x_j$ 后的坐标。它的 Jacobian 是 $|\partial_j u(x)|$。按何处有非零分量划分，再用上一章的单射分片，满梯度部分可分成不交片 $E_i$，在每片上相应的 $F_i$ 双 Lipschitz。记 $D_i=F_i(E_i)$，令 $x_i(y,t)$ 为逆；它是把一个函数值 $g_i(y,t)$ 插回 $y$ 的第 $j$ 个位置。用实值 Lipschitz 延拓，可在全 $\mathbb R^n$ 定义 $g_i$，不必要求 $D_i$ 自身开。

**引理 31.2（切片的图形面积因子）。** 对几乎每个 $(y,t)\in D_i$，取 $x=x_i(y,t)$，有
$$
        \sqrt{1+|\nabla_y g_i(y,t)|^2}
                       =\frac{|\nabla u(x)|}{|\partial_j u(x)|}.
 \tag{31.1}
$$

**证明。** 设 $s=(y,t)=F_i(x)$。因为逆在片上 Lipschitz，若 $s'\in D_i$ 趋向 $s$，逆点 $x'$ 满足 $|x'-x|\le M|s'-s|$。在 $x$ 处用 $F_i$ 可微，反解
$$
 s'-s=DF_i(x)(x'-x)+o(|x'-x|)
 \quad\Longrightarrow\quad
 x'-x=DF_i(x)^{-1}(s'-s)+o(|s'-s|).
$$
这先只给出了沿 $D_i$ 的近似。在 $D_i$ 的密度点，若延拓的 $g_i$ 可微，其微分只能等于这个近似的第 $j$ 个坐标：任一方向的短线段端点，都可在一个相对半径任意小的邻球中由 $D_i$ 的点逼近，否则会破坏密度。由密度定理和 Rademacher 定理，这些条件几乎处处成立。最后固定 $t$，线性化 $u(x)=t$ 得
$\nabla_y g_i=-\nabla_{\widehat x_j}u/\partial_j u$，代入即得 (31.1)。$\square$

这里没有用开邻域上的逆函数定理。片可能分布得很碎；用的是片上的逆 Lipschitz 性、原映射在一个点的线性近似，以及密度点对所有方向的检验。

## 31.3 余面积公式：一维高度积分外加每层的面积

**定理 31.3（Lipschitz 标量余面积）。** 若 $w:U\to[0,\infty]$ 是 Borel 函数，则
$$
       \int_U w(x)|\nabla u(x)|\,dx
          =\int_{\mathbb R}\left(
             \int_{u^{-1}(\{t\})} w(x)\,d\mathcal H^{n-1}(x)
                           \right)dt .
 \tag{31.2}
$$
在无梯度点将其补零，取 $0\cdot\infty=0$。右侧内层积分关于 $t$ 对 Lebesgue 完备化后可测。

**证明。** 先在单射片 $E_i$ 上，由 [面积公式](30_lipschitz_area_formula_and_rank_loss.md) 作 $x\mapsto(y,t)$ 的带权换元：
$$
 \int_{E_i} w(x)|\nabla u(x)|\,dx
   =\int_{D_i} w(x_i(y,t))\,
             \frac{|\nabla u(x_i(y,t))|}{|\partial_j u(x_i(y,t))|}\,dy\,dt .
$$
片的像可测，且右侧是非负函数，故可用 Tonelli。对几乎每个 $t$，固定 $t$ 的 $g_i$ 是 $y$ 的 Lipschitz 函数，其图形以 $y\in (D_i)_t$ 为参数。全变量的微分在这些切片上几乎处处给出 $y$ 微分；图形映射的 Gram 矩阵是 $I+\nabla_y g_i(\nabla_y g_i)^\top$，其 Jacobian 是 (31.1) 左侧。再用一次面积公式，这次从 $\mathbb R^{n-1}$ 映入 $\mathbb R^n$，便把 $dy$ 的内层积分恰好换成 $E_i\cap u^{-1}(\{t\})$ 上的 $\mathcal H^{n-1}$ 积分。若某些切片域只在 Lebesgue 完备化后可测，先取 Borel 代表；其零测差通过 Lipschitz 图形仍是面积零。

最后对所有不交片求和；剩下的不可微点、梯度零点在左边没有贡献，在右边由引理 31.1 也对几乎所有 $t$ 没有贡献。由此同时得到可测性和公式。$n=1$ 时内层是数原像，得到上一章一维面积公式的版本。$\square$

有时要计算的不是 $\int w|\nabla u|$，而是某个高度带占用的体积。在梯度不为零的部分给切片除以 $|\nabla u|$ 即可；若有正体积的平台，必须另外放回它在单一高度的质量，不能把除零当成解法。积分几何的早期原始来源可参看 [Federer 的论文](https://doi.org/10.2307/1990870)。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1** 取 $u(x)=a\cdot x$、$a\in\mathbb R^n\setminus\{0\}$。用旋转坐标和 Fubini 直接核对 (31.2)，指出向法线方向移动距离 $ds$ 对应的高度变化是多少。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2** 对 $u(x)=|x|$，用余面积公式和球体积 $|B_R|=\omega_n R^n$ 算出半径为 $r>0$ 的球面的 $\mathcal H^{n-1}$ 测度。说明怎样把几乎处处的答案提升到所有 $r>0$。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3** 在 $U=(1,2)\times(0,1)$ 取 $u(x,y)=xy$、$w(x,y)=x/\sqrt{x^2+y^2}$。分别计算 (31.2) 的左边和每个高度的带权积分，再核对右边。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4** 在 $U=(-1,1)\times(0,1)^{n-1}$ 取 $u(x)=\max(x_1,0)$。列出对所有高度的切片面积（允许无穷大），并直接核对 (31.2) 在 $w=1$ 时如何对平台计数。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5** 令 $R$ 为 $u$ 可微且 $|\nabla u|>0$ 的点集，定义 $\nu(A)=|R\cap u^{-1}(A)|$，其中 $A\subset\mathbb R$ 为 Borel 集。求 $\nu$ 关于 Lebesgue 测度的密度。再说明把 $R$ 换成整个 $U$ 时为什么不一定仍然绝对连续。

</div>

[本章习题解答](SOLUTIONS.md#第三十一章)

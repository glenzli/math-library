# #h-3825b79f012cd237 高度坐标与切片面积因子

令 $n\ge2$，$U\subset\mathbb R^n$ 开，$u:U\to\mathbb R$ 为 $L$-Lipschitz 函数。记 $E_t=E\cap u^{-1}(\{t\})$。切片用归一化的 $\mathcal H^{n-1}$，未必本身就是一张光滑曲面。

在 $\partial_j u(x)\ne0$ 的可微点，考虑映射 $F(x)=(\widehat x_j,u(x))$，其中 $\widehat x_j$ 是删掉 $x_j$ 后的坐标。它的 Jacobian 是 $|\partial_j u(x)|$。按何处有非零分量划分，再用上一章的单射分片，满梯度部分可分成不交片 $E_i$，在每片上相应的 $F_i$ 双 Lipschitz。记 $D_i=F_i(E_i)$，令 $x_i(y,t)$ 为逆；它是把一个函数值 $g_i(y,t)$ 插回 $y$ 的第 $j$ 个位置。用实值 Lipschitz 延拓，可在全 $\mathbb R^n$ 定义 $g_i$，不必要求 $D_i$ 自身开。

引理 #h-f3744d550789ba9a（切片的图形面积因子）： 对几乎每个 $(y,t)\in D_i$，取 $x=x_i(y,t)$，有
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

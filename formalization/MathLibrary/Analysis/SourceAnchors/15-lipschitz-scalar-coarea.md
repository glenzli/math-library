# #h-e435e449570413ff Lipschitz 标量余面积

令 $n\ge2$，$U\subset\mathbb R^n$ 开，$u:U\to\mathbb R$ 为 $L$-Lipschitz 函数。记 $E_t=E\cap u^{-1}(\{t\})$。切片用归一化的 $\mathcal H^{n-1}$，未必本身就是一张光滑曲面。

定理 #h-007ddcf1d931d937（Lipschitz 标量余面积）： 若 $w:U\to[0,\infty]$ 是 Borel 函数，则
$$
       \int_U w(x)|\nabla u(x)|\,dx
          =\int_{\mathbb R}\left(
             \int_{u^{-1}(\{t\})} w(x)\,d\mathcal H^{n-1}(x)
                           \right)dt .
 \tag{31.2}
$$
在无梯度点将其补零，取 $0\cdot\infty=0$。右侧内层积分关于 $t$ 对 Lebesgue 完备化后可测。

**证明。** 先在单射片 $E_i$ 上，由 @h-166c68a17af509b5 作 $x\mapsto(y,t)$ 的带权换元：
$$
 \int_{E_i} w(x)|\nabla u(x)|\,dx
   =\int_{D_i} w(x_i(y,t))\,
             \frac{|\nabla u(x_i(y,t))|}{|\partial_j u(x_i(y,t))|}\,dy\,dt .
$$
片的像可测，且右侧是非负函数，故可用 Tonelli。对几乎每个 $t$，固定 $t$ 的 $g_i$ 是 $y$ 的 Lipschitz 函数，其图形以 $y\in (D_i)_t$ 为参数。全变量的微分在这些切片上几乎处处给出 $y$ 微分；图形映射的 Gram 矩阵是 $I+\nabla_y g_i(\nabla_y g_i)^\top$，其 Jacobian 是 @h-f3744d550789ba9a 左侧。再用一次面积公式，这次从 $\mathbb R^{n-1}$ 映入 $\mathbb R^n$，便把 $dy$ 的内层积分恰好换成 $E_i\cap u^{-1}(\{t\})$ 上的 $\mathcal H^{n-1}$ 积分。若某些切片域只在 Lebesgue 完备化后可测，先取 Borel 代表；其零测差通过 Lipschitz 图形仍是面积零。

最后对所有不交片求和；剩下的不可微点、梯度零点在左边没有贡献，在右边由@h-ddfbf26a88494963 也对几乎所有 $t$ 没有贡献。由此同时得到可测性和公式。$n=1$ 时内层是数原像，得到上一章一维面积公式的版本。$\square$

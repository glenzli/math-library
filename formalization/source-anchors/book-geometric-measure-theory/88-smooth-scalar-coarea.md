# #h-f6868996a845c725 标量余面积公式

定理 #h-11406662d1783b3c（原定理9.4）：对任意 $g:U\to[0,\infty]$ 非负 Borel，
$$
\int_U g(x)|\nabla f(x)|\,d\mathcal L^d(x)
=\int_{\mathbb R}\left(\int_{\Sigma_t}g(x)\,d\mathscr H^{d-1}(x)\right)dt .
\tag{9.5}
$$
乘积在 $\nabla f=0$ 处取零。右侧内积分作为 Lebesgue 可测函数积分，并不声称它在每一个高度都有限。

**证明。** 体积端可略去 $C_f$。水平集端由引理 9.3，对几乎每个 $t$，临界部分的 $\mathscr H^{d-1}$ 测度为零，在其上积分非负函数也为零，即使该函数在零测部分取无穷。故完整的内积分在一个 Lebesgue 零测集外等于（9.2）的内积分；Lebesgue 测度完备，因而它也可测。再用命题 9.2 即得公式。更一般的 Lipschitz 映射及高维目标情形可参见 [Federer《Geometric Measure Theory》](https://doi.org/10.1007/978-3-642-62010-2)；这里的证明只使用标量的 $C^1$ 局部坐标和临界集覆盖。

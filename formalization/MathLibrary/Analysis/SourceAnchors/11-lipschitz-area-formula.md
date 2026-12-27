# #h-13a1389abf63dc46 Lipschitz 面积公式

令 $1\le m\le N$，$U\subset\mathbb R^m$ 为开集，$f:U\to\mathbb R^N$ 为 Lipschitz 映射。记 $\mathcal H^m$ 为归一化的 $m$ 维 Hausdorff 测度：先以小直径集合覆盖，按直径的 $m$ 次幂计价，再让最大允许直径趋零；乘一个只依赖 $m$ 的常数，使它在任意 $m$ 维仿射平面上等于通常的 $m$ 维 Lebesgue 测度。这个归一化存在：在 $\mathbb R^m$ 的小立方体上用立方网格给出有限上界，而任意小直径集合可装进同阶体积的小立方体，给出严格正的下界；平移不变、局部有限的 Borel 测度只能是 Lebesgue 测度的常数倍。

定理 #h-166c68a17af509b5（Lipschitz 面积公式）： 对 Borel 集 $E\subset U$，
$$
       \int_E J_f(x)\,dx
        =\int_{\mathbb R^N}
             \#\{x\in E:f(x)=y\}\,d\mathcal H^m(y).
 \tag{30.4}
$$
更一般地，对非负 Borel 权重 $w$，左边改成 $\int_E wJ_f$，右边就改成对每个原像的 $w(x)$ 求和再积分。原像无穷时，和按有限部分和的上确界理解。

**证明。** 不可微点的像由 @h-ae1b0c5fdd7bd900 为零，降秩点的像由@h-ca95ed5ccd8322fc 为零；这些点在左边也不计质量。把余下部分按@h-cdf76ea61a5d3383 处理。设 $F$ 是一个分片与 $E$ 的交集。由 (30.3)，从 $A_j(F)$ 到 $f(F)$ 的映射及其逆分别有 Lipschitz 常数 $1+\varepsilon$ 与 $(1-\varepsilon)^{-1}$，故
$$
 (1-\varepsilon)^m J(A_j)|F|\le
       \mathcal H^m(f(F))\le (1+\varepsilon)^m J(A_j)|F|.
$$
相同的两个因子也分别上下控制 $\int_F J_f$：在每个点用所有向量的长度作二次型比较
$(1-\varepsilon)^2 A_j^\top A_j\preceq Df^\top Df\preceq(1+\varepsilon)^2 A_j^\top A_j$，再取行列式的平方根。对 Borel 的 $F$，像的可测性也可直接由内逼近得出：原空间用可数个紧集覆盖到零测剩余，紧集的像紧，剩余的像依 @h-ae1b0c5fdd7bd900 为零。

因为每片上单射，按片对像的测度求和，正好积分原像重数。各片误差比较因子最多为 $[(1+\varepsilon)/(1-\varepsilon)]^m$，上下比较后令 $\varepsilon\downarrow0$ 即得等式。对权重，先用集合指示函数、再用有限的非负线性组合与单调收敛，就得到所述推广。$\square$

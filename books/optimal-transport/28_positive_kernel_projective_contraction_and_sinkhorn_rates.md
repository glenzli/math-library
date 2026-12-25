# 第二十八章　不断交替归一两个边际，为什么在严格正的核上会有几何收敛速度

第十五章证明了有限熵正则传输的 Sinkhorn 交替缩放；第二十六、二十七章进一步说明 Schrödinger 桥的端点因子也由同样的缩放决定。不过端点因子本身并不唯一：一个因子乘正数，另一个除以它，整个耦合不变。因此直接比较向量差的欧氏范数可能把无意义的尺度变化当成算法误差。本章采用正向量的射影距离，证明正矩阵乘法的一个显式收缩因子，并进而获得交替缩放在忽略公共比例意义下的几何速度。

## 28.1　测量相对比例而不是向量大小

对维数相同的严格正向量 $x,y$，定义 Hilbert 射影距离
$$
 d_{\rm H}(x,y)=\log\max_i\frac{x_i}{y_i}
                   -\log\min_i\frac{x_i}{y_i}
              =\operatorname{osc}(\log x-\log y),
 \tag{28.1}
$$
其中 $\operatorname{osc}(z)=\max_i z_i-\min_i z_i$。其值非负，且为零当且仅当 $x$ 与 $y$ 相差一个公共正比例。对数坐标中，$\operatorname{osc}$ 满足齐次性和三角不等式，所以在商空间 $\mathbb R^m/\mathbb R\mathbf1$ 上给出真正的范数，(28.1) 即该商的距离。可用最后一个对数坐标为零的代表来实现这个有限维完备空间。

若 $r>0$ 为固定向量，则逐项乘法、除法及取倒数具有
$$
 d_{\rm H}(r\odot x,r\odot y)=d_{\rm H}(x,y),\qquad
 d_{\rm H}(r/x,r/y)=d_{\rm H}(x,y) .
 \tag{28.2}
$$
这些式子由取对数后差向量保持或变号得到。正矩阵乘法却不是逐项操作：每一行会对多个分量作不同的加权平均，其结果通常会缩小这类相对差异。

## 28.2　两个概率向量的似然比范围能控制多大差异

设有限概率向量 $p,q$ 严格正，并定义
$$
 R_j=\frac{p_j}{q_j},\quad a=\min_j R_j,\quad b=\max_j R_j .
$$
因为 $\sum_j q_jR_j=1$，有 $a\le1\le b$。以下总变差距离取 $\|p-q\|_{\rm TV}=\frac12\sum_j|p_j-q_j|$。

**引理 28.1（有界似然比的总变差界）。** 若 $b/a\le\Theta$（$\Theta\ge1$），则
$$
 \|p-q\|_{\rm TV}
 \le \frac{\sqrt\Theta-1}{\sqrt\Theta+1}.
 \tag{28.3}
$$
因此对任何实向量 $h$，
$$
 |\langle p-q,h\rangle|
  \le \|p-q\|_{\rm TV}\operatorname{osc}(h).
 \tag{28.4}
$$

**证明。** 若 $a=b$，两概率相同，结论显然成立。否则 $r\mapsto(r-1)_+$ 在 $[a,b]$ 上凸，处于其端点连线之下，所以
$$
 \sum_jq_j(R_j-1)_+\le
       \frac{(b-1)(1-a)}{b-a}.
$$
左侧等于 TV 距离（正负差的和相消）。记 $\theta=b/a>1$，将右侧改写为
$$
 \frac{\theta+1-\theta a-a^{-1}}{\theta-1}
 \le\frac{\theta+1-2\sqrt\theta}{\theta-1}
 =\frac{\sqrt\theta-1}{\sqrt\theta+1}
 \le \frac{\sqrt\Theta-1}{\sqrt\Theta+1}.
$$
中间用算术几何均值不等式，其后最后一函数在 $\theta\ge1$ 上递增。证明 (28.4) 时给 $h$ 减去其最小值，不改变内积（因为 $\sum(p_j-q_j)=0$），从而使 $h$ 的值落在 $[0,\operatorname{osc}(h)]$；分离正负差即可得到双侧上界。$\square$

## 28.3　严格正矩阵的射影收缩

设 $K=(K_{ij})$ 是一个每项严格为正的有限矩阵（可为长方形）。定义交叉比界及其收缩常数
$$
 \Theta(K)=\max_{i,\ell,j,k}
     \frac{K_{ij}K_{\ell k}}{K_{ik}K_{\ell j}}\ge1,
 \qquad \tau(K)=\frac{\sqrt{\Theta(K)}-1}
                          {\sqrt{\Theta(K)}+1}\in[0,1).
 \tag{28.5}
$$
因全部元素正且有限，$\Theta(K)$ 有限。交叉比不依赖正的行列缩放。

**定理 28.2（正核的 Hilbert 距离收缩）。** 对任意适合矩阵乘法维数的正向量 $x,y$，
$$
 d_{\rm H}(Kx,Ky)\le\tau(K)d_{\rm H}(x,y).
 \tag{28.6}
$$

**证明。** 取 $u=\log y$、$h=\log x-\log y$，沿对数直线 $u(s)=u+sh$，$0\le s\le1$。记 $F_i(u)=\log(\sum_j K_{ij}e^{u_j})$。沿该线求导，
$$
 \frac d{ds}F_i(u(s))=\sum_j p_{ij}(s)h_j,\qquad
 p_{ij}(s)=\frac{K_{ij}e^{u_j(s)}}{\sum_k K_{ik}e^{u_k(s)}} .
$$
对固定的行 $i$，$p_i(s)$ 是严格正的概率向量。对任意两行 $i,\ell$，比值 $p_{ij}/p_{\ell j}$ 等于 $K_{ij}/K_{\ell j}$ 乘一个与 $j$ 无关的正数，故在 $j$ 上的最大比值与最小比值之比不超过 $\Theta(K)$。由引理28.1，
$$
 \left|\frac d{ds}\big(F_i(u(s))-F_\ell(u(s))\big)\right|
 \le \tau(K)\operatorname{osc}(h).
$$
沿 $s$ 积分，对全部行对取最大差，即得到 $F(\log x)-F(\log y)$ 的振幅不超过右侧，按 (28.1) 正是 (28.6)。$\square$

若已知所有矩阵元素在 $[\underline K,\overline K]$ 内（$\underline K>0$），则 $\Theta(K)\le(\overline K/\underline K)^2$，所以还可用更容易计算的充分常数
$$
 \tau(K)\le\frac{\overline K-\underline K}
                 {\overline K+\underline K}.
$$
交叉比的形式通常更灵活，因为某些很不均匀的行质量只改变行缩放，本来就不应降低射影收缩速度。特别地，若 $K_{ij}=r_i s_j>0$ 为秩一正矩阵，则全部交叉比均一，$\tau(K)=0$，$Kx$ 的射影方向与输入无关。

## 28.4　一次完整边际校准的收敛速度

给定严格正的两个概率向量 $\mu,\nu$，以及尺寸与它们相配的严格正矩阵 $K$。第十五章中的交替缩放可写成
$$
 u^{(n)}=\mu/(Kv^{(n)}),\qquad
 v^{(n+1)}=\nu/(K^\mathsf T u^{(n)}),\qquad v^{(0)}>0,
 \tag{28.7}
$$
除法均逐坐标进行。记完整更新为 $T(v)=\nu/[K^\mathsf T(\mu/(Kv))]$。因 $\Theta(K^\mathsf T)=\Theta(K)$，结合 (28.2)–(28.6) 有
$$
 d_{\rm H}(T(v),T(w))\le q\,d_{\rm H}(v,w),
                   \qquad q=\tau(K)^2<1.
 \tag{28.8}
$$

**定理 28.3（列权的射影几何收敛）。** 上述问题有唯一的射影正解类 $[v^*]$，可取其任一代表 $v^*>0$ 都使 $T(v^*)=v^*$。设 $u^*=\mu/(Kv^*)$，则唯一耦合
$$
 \pi^*=\operatorname{diag}(u^*)K\operatorname{diag}(v^*)
$$
具有边际 $\mu,\nu$，并且
$$
 d_{\rm H}(v^{(n)},v^*)\le q^n d_{\rm H}(v^{(0)},v^*).
 \tag{28.9}
$$
这里的唯一性指正的行列缩放解（与第十四、十五章的严格凸熵最小问题的唯一缩放型耦合相同）。

**证明。** 更新 $T$ 是正一齐次映射，即 $T(cv)=cT(v)$ 对 $c>0$ 成立，故在对数商空间中定义良好。该空间完备，(28.8) 给严格收缩，所以 Banach 不动点定理给唯一射影不动点及 (28.9)。初看只能断言 $T(v^*)=c v^*$（某个 $c>0$）。但令 $u^*=\mu/(Kv^*)$，对应矩阵的行和严格等于 $\mu$，其总质量为一；列和满足
$$
 v_j^*(K^\mathsf Tu^*)_j=\nu_j/c,
$$
所以总质量也是 $1/c$。于是 $c=1$，代表实际是不动点，列边际也为正确的 $\nu$。若有另一对正缩放解，列因子的射影类也须固定，故只相差公共正比例；行因子由第一步确定，只能相差倒比例，生成的耦合完全相同。$\square$

这是在严格正核假设下的完整射影收敛论证。若某些 $K_{ij}=0$，交叉比界可能失效，算法仍可能有解并能收敛，但必须用图的支撑和可行性条件另行分析。若核极不均匀，$\tau(K)$ 接近一，这个几何收敛证书可能很保守；它不等同于实际运行速度的精确预测。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　距离只测相对比例。** 对 $x=(2,6,4),y=(1,2,4)$，求 $d_{\rm H}(x,y)$；将 $y$ 乘十后是否改变？对固定正向量 $r$ 论证逐项除法等距。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　两点概率的锐例。** 取 $p=(3/4,1/4),q=(1/4,3/4)$，求似然比的最大最小比值 $\Theta$、真实 TV，核对 (28.3) 是否取等。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　两个行列交叉比。** 对 $K=\begin{pmatrix}4&1\\1&4\end{pmatrix}$，求 $\Theta(K),\tau(K),q$，并说明正行列缩放是否改变这些值。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　秩一正核的一步结果。** 令 $K_{ij}=r_i s_j>0$，给严格正概率边际 $\mu,\nu$，证明从任意正初始 $v^{(0)}$ 出发，一次完整更新 (28.7) 后即得到正确的列因子射影类，并求唯一缩放耦合。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　收缩因子接近一的代价。** 若已知 $q\le9/10$，$d_{\rm H}(v^{(0)},v^*)\le1$，利用 (28.9) 给出使射影距离不超过 $10^{-2}$ 的一个充分整数迭代次数。

</div>

[查看本章题解](SOLUTIONS.md#第二十八章)

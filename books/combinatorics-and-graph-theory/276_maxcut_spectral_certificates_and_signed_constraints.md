# 第二百七十六章　最大割的谱证书、奇圈的精确松弛与带符号二元约束

最大割的高斯舍入给出一个普适的近似比，但我们有时希望知道某个具体问题的半正定松弛是否精确、或者一个特定的谱结构能否直接给出上界。利用图的 Laplace 矩阵，可以把所有边贡献合并为一个矩阵迹；如果能构造一个适当的对角矩阵盖住 Laplace 矩阵，就得到对所有向量解有效的有限证书。这种证书在奇圈中还能和一个完全显式的向量排列相合。最后，当边不仅要求两端不同，还可能要求两端相同，我们仍能复用同一个高斯夹角比较。

## 276.1 Laplace 矩阵将向量目标化为迹

设 $G$ 为带非负边权的无向简单图。令 $W$ 为对称加权邻接矩阵（对角为零），$D$ 为加权度数的对角矩阵，$L=D-W$ 为 Laplace 矩阵。对任意向量 $x$，$x^{\mathsf T}Lx=\sum_{uv\in E}w_{uv}(x_u-x_v)^2\ge0$，所以 $L$ 半正定。

对[第 275 章](275_maxcut_sdp_and_goemans_williamson_rounding.md)的合法向量松弛，Gram 矩阵 $X$ 满足 $X\succeq0$、$X_{vv}=1$。我们有
$$
 \frac14\operatorname{tr}(LX)
 =\frac14\left(\sum_vD_{vv}X_{vv}-\sum_{u,v}W_{uv}X_{uv}\right)
 =\sum_{uv\in E}w_{uv}\frac{1-X_{uv}}2,
$$
其中把无向边在两个方向出现的贡献合并。于是
$$
 \operatorname{SDP}(G)=\frac14\max_{X\succeq0,X_{vv}=1}\operatorname{tr}(LX).
 \tag{276.1}
$$

## 276.2 对角矩阵盖住 Laplace 矩阵即得到上界证书

**命题（弱对偶证书）。** 若实向量 $y$ 满足
$$
 \operatorname{Diag}(y)-L\succeq0,
$$
则
$$
 \operatorname{MC}(G)\le\operatorname{SDP}(G)\le\frac14\sum_v y_v.
 \tag{276.2}
$$

**证明。** 对任一合法 Gram 矩阵 $X$，由两个半正定矩阵的迹乘积非负（第 273.3 节），有
$$
 0\le\operatorname{tr}((\operatorname{Diag}(y)-L)X)
 =\sum_vy_v-\operatorname{tr}(LX).
$$
代入式 (276.1)，再取最大值即得结论。证毕。

特别地，如果 $L$ 的最大特征值为 $\lambda_{\max}(L)$，选择 $y_v=\lambda_{\max}(L)$，则由于 $\lambda_{\max}I-L$ 的各个特征值都非负，它半正定。而式 (276.2) 给
$$
 \operatorname{SDP}(G)\le\frac{|V|}{4}\lambda_{\max}(L).
 \tag{276.3}
$$
此处没有调用半正定规划强对偶定理；只是验证了一个候选对偶上界的有效性。若能找一个原始向量解达到同一值，就可直接同时证明上下界取等。

## 276.3 奇圈的精确半正定松弛值

设 $G=C_n$ 是长度为奇数 $n\ge3$ 的圈，边权均为一。其普通最大割为 $n-1$：沿圈走一周，每次跨割改变符号，最后回到起始符号要求跨割边数为偶数；$n$ 为奇数，故至多 $n-1$ 条。沿前 $n-1$ 条边交替着色可以做到这一数值。

对于 Laplace 矩阵，令 $\zeta=e^{2\pi i/n}$，对 $k=0,\ldots,n-1$ 取 Fourier 向量 $f^{(k)}_j=\zeta^{kj}$（$j=0,\ldots,n-1$）。因为每个顶点的两个邻点是下标前后各一（按模 $n$），有
$$
 (Lf^{(k)})_j=2f^{(k)}_j-f^{(k)}_{j-1}-f^{(k)}_{j+1}
 =[2-2\cos(2\pi k/n)]f^{(k)}_j.
$$
这些 Fourier 向量构成复向量空间一组基（不同的字符正交），因而得到所有特征值；实对称矩阵的这一组特征值本身为实数。$n$ 为奇数时，余弦最小值在最接近角度 $\pi$ 的两个指标上取得，等于 $-\cos(\pi/n)$。所以 $\lambda_{\max}(L)=2+2\cos(\pi/n)$，式 (276.3) 给出
$$
 \operatorname{SDP}(C_n)\le\frac n2(1+\cos(\pi/n)).
$$

反向构造单位向量。令 $\theta=\pi-\pi/n$，取第 $j$ 个点的向量
$$
 u_j=(\cos(j\theta),\sin(j\theta)),\qquad 0\le j<n.
$$
因为 $n\theta=(n-1)\pi$ 为 $2\pi$ 的整数倍，该排列在走完一圈后闭合（包含最后一个点与零号点的边）。每条边两向量内积为 $\cos\theta=-\cos(\pi/n)$，故向量目标达到以上谱上界。因此

**定理。** 对奇数 $n\ge3$，
$$
 \operatorname{MC}(C_n)=n-1,\qquad
 \operatorname{SDP}(C_n)=\frac n2(1+\cos(\pi/n)).
 \tag{276.4}
$$
例如五边形的最大割为四，而半正定值为 $(5/2)(1+\cos(\pi/5))$，严格大于四。这说明即使最简单的稀疏图之一，向量松弛也可能严格放宽离散问题；而随着奇圈长度增加，式 (276.4) 的两值之比趋于一。

## 276.4 边约束可以同时要求同号或异号

最大割要求每条边两端异号。更一般地，对图的每条边指定一个符号 $b_{uv}\in\{-1,1\}$ 以及权重 $w_{uv}\ge0$，要求 $s_us_v=b_{uv}$。若边符号为一，要求两端同号；若为负一，要求异号。这可以理解为带权的二元线性方程：令 $s_v=(-1)^{x_v}$（$x_v\in\mathbb F_2$），则每条边要求 $x_u+x_v$ 等于一个给定的二元值（模二）。其目标是最大化被满足的方程权重和，不一定要求所有方程同时满足。

离散与向量目标分别为
$$
 W(s)=\sum_{uv}w_{uv}\frac{1+b_{uv}s_us_v}{2},\qquad
 V(X)=\sum_{uv}w_{uv}\frac{1+b_{uv}X_{uv}}2.
$$
用同一高斯超平面对单位向量舍入。对于单条约束，设
$$
 \theta=\arccos(-b_{uv}X_{uv}).
$$
由于 $\langle u_u,-b_{uv}u_v\rangle=-b_{uv}X_{uv}$，边约束 $s_us_v=b_{uv}$ 被满足恰当且仅当 $\operatorname{sgn}\langle g,u_u\rangle$ 与 $\operatorname{sgn}\langle g,-b_{uv}u_v\rangle$ 异号。这一说法忽略概率零的边界事件。因此其满足概率仍为 $\theta/\pi$，而向量目标中该边的未乘权贡献为 $(1-\cos\theta)/2$。

由上一章 Goemans–Williamson 常数的定义，前者至少为 $\alpha_{\mathrm{GW}}$ 乘后者。乘非负边权并相加，可知舍入的期望满足权重至少为 $\alpha_{\mathrm{GW}}$ 乘原向量目标。对优化后的向量松弛，同样得到与最大割相同的近似比例关系。

值得注意的是，如果把未满足的权重作为需要最小化的目标，那么上述比值控制的是满足权重，不能立即转化为相同的未满足权重乘法近似比。这两类目标的最佳值之间虽相差一个固定总权重，但乘法近似误差并不随这项减法保持不变。

## 习题

<div data-mb-exercise="ch276-ex01">

设 $G$ 为含 $n$ 个顶点的 $d$ 正则二部图（单位边权），证明 $L$ 的最大特征值为 $2d$（当 $d=0$ 时也成立）。由式 (276.3) 证明半正定松弛恰等于普通最大割。

</div>

<div data-mb-exercise="ch276-ex02">

用式 (276.4) 计算三角形及五边形的半正定松弛最优值与实际最大割。解释为什么奇圈的最大割数必须为偶数。

</div>

<div data-mb-exercise="ch276-ex03">

对任意长度为奇数的圈，验证向量角度步长 $\theta=\pi-\pi/n$ 使末尾与开头之间的边也恰具有内积 $\cos\theta$，而不仅是其他 $n-1$ 条边都具有同样内积。

</div>

<div data-mb-exercise="ch276-ex04">

某条单位权重带符号约束要求两端同号，向量内积为 $1/2$。计算半正定目标贡献及随机舍入满足此约束的概率。如果该约束改成要求异号，相应两项各为何？

</div>

<div data-mb-exercise="ch276-ex05">

设带符号约束总权重为 $W_{\mathrm{tot}}$，最大满足权重为 $P$，最小未满足权重为 $D=W_{\mathrm{tot}}-P$。如果某算法保证期望满足权重至少 $\alpha P$（$0<\alpha<1$），推导它对期望未满足权重的上界，并说明为什么这通常不是以 $D$ 为基准的乘法近似保证。

</div>

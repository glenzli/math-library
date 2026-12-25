# 第三十八章　把圆形声腔拉长一点，哪一对频率先分开

圆形声腔里，同样的角向波纹转过一个角度，频率不会改变。把圆盘略微拉成椭圆，原本同频的两种驻波却未必还同频：它们的波腹朝向不同，看见的墙面位移也不同。这里先不求变形以后完整的声场，而把问题缩到原来的两个振型上。这样不仅能算出频差，还能回答哪个方向的变形根本不在一阶起作用，以及两条曲线相交时如何区分振型分支与排序频率。

## 38.1　频率重合时，先找一个小矩阵

在有光滑边界的有界平面区域 $\Omega$ 上，取定压边界 $u=0$。写 $\lambda=k^2$，角频率是 $\omega=c_s\sqrt{\lambda}$，其中 $c_s$ 是固定声速。令 $\Phi_t(x)=x+tV(x)$（或取初速度相同的光滑变形），$\Omega_t=\Phi_t(\Omega)$，$h=V\cdot\nu$ 是原边界上的向外法向速度。以下以 $\Phi_t$ 关于 $t$ 解析且在 $t=0$ 附近为光滑微分同胚为假设。形变幅度 $t$ 无量纲，$h$ 与半径同单位。

**引理 38.1（重频的一阶矩阵）。** 将变域上的能量和质量分别记为 $a_t,b_t$，通过 $\Phi_t$ 拉回到固定空间。若 $\lambda$ 是重数 $d$ 的孤立本征值，$u_1,\ldots,u_d$ 在其本征空间中关于 $b_0$ 正交归一，则从它分出的 $d$ 个本征值有展开 $\lambda+t\mu_j+O(t^2)$（作为多重集合），$\mu_j$ 是矩阵
$$
 Q_{ij}=a'_0(u_i,u_j)-\lambda b'_0(u_i,u_j)
 \tag{38.1}
$$
的本征值。这个结论也适用于刚性壁的 Neumann 问题。

**证明。** 固定能量空间取 $H^1_0(\Omega)$（Neumann 则用 $H^1(\Omega)$），以 $a_0+b_0$ 为内积。令 $B_t,M_t$ 表示形式 $a_t+b_t,b_t$ 的有界算子。$B_0=I$；当 $t$ 小时，$B_t$ 一致正定，$B_t^{-1/2}$ 由 $B_t-I$ 的收敛幂级数给出。$M_t$ 紧，因为质量形式通过有界光滑域上的紧嵌入 $H^1\hookrightarrow L^2$。因此 $K_t=B_t^{-1/2}M_tB_t^{-1/2}$ 是关于 $t$ 解析的紧自伴家族，非零本征值与原问题通过 $\kappa=1/(1+\lambda)$ 对应。

取小圆围住 $\kappa$ 而避开其余谱，沿小圆积分 resolvent 得解析谱投影 $P_t$；解析性也可由固定圆上对 $K_t-K_0$ 展开 Neumann 级数看出。$B_t^{-1/2}P_tu_i$ 张成相应的广义本征空间，从 $u_i$ 出发对其做 $b_t$ 正交归一（可右乘质量 Gram 矩阵的逆平方根），得 $v_i(t)$。谱簇等于对称矩阵 $a_t(v_i(t),v_j(t))$ 的谱。该矩阵在零处等于 $\lambda I$，求导时 $\dot v_i$ 的能量项按原弱特征方程等于 $\lambda$ 倍的质量项；对 $b_t(v_i,v_j)=\delta_{ij}$ 求导，恰得 (38.1)。实对称矩阵的有序谱在算子范数下是 Lipschitz 的，故二阶余项在本征值上仍为 $O(t^2)$。$t<0$ 时按数值排序的标签可与 $t>0$ 相反。$\square$

## 38.2　定压壁上只需要测法向导数

**定理 38.2（Dirichlet 形变矩阵）。** 在上述条件下，
$$
 Q_{ij}=-\int_{\partial\Omega} h\,(\partial_\nu u_i)(\partial_\nu u_j)\,dS .
 \tag{38.2}
$$
特别地，只要 $h\ge0$，整个谱簇的一阶斜率都非正。

**证明。** 设 $u,v$ 属于该本征空间。Jacobian 的导数是 $\operatorname{div}V$，移到固定区域后的梯度是 $D\Phi_t^{-T}\nabla u$。所以 (38.1) 的积分密度为
$$
 (\operatorname{div}V)(\nabla u\cdot\nabla v-\lambda uv)
 -\nabla u^\top(DV+DV^\top)\nabla v .
 \tag{38.3}
$$
用 $-\Delta u=\lambda u$、$-\Delta v=\lambda v$ 以及乘积公式，它是下列向量场的散度：
$$
 (\nabla u\cdot\nabla v-\lambda uv)V
 -(V\cdot\nabla u)\nabla v-(V\cdot\nabla v)\nabla u .
 \tag{38.4}
$$
光滑域上的特征函数有足够边界正则性，可在边界求上述通量。$u=v=0$ 使两梯度只剩法向分量，三项合为 $-h\,\partial_\nu u\,\partial_\nu v$。于是得到 (38.2)，而矩阵在向量 $w$ 上的二次型是 $-\int h\bigl|\partial_\nu \sum_iw_i u_i\bigr|^2dS$。$\square$

该式是 Hadamard 边界变分。这里只讨论光滑形变和完整谱簇；更一般边界条件与重数的系统推导见 [Grinfeld 的论文](https://doi.org/10.1007/s10957-010-9681-6)。

## 38.3　圆盘只读墙位移的第 $2m$ 次谐波

取半径 $R$ 的圆盘，令 $z=kR$ 为 $J_m$ 的正根，$m\ge1$，并假定该本征值只来自这一径向根和角向族，因而重数恰为二。记
$$
 \bar h=\frac1{2\pi}\int_0^{2\pi}h\,d\theta,\qquad
 h_c=\frac1{\pi}\int_0^{2\pi}h\cos(2m\theta)\,d\theta,\qquad
 h_s=\frac1{\pi}\int_0^{2\pi}h\sin(2m\theta)\,d\theta .
$$
在 $\cos m\theta,\sin m\theta$ 对应的正交归一基中，矩阵和斜率分别为
$$
 Q=-\frac{2\lambda}{R}\left[
 \bar h I+\frac12
 \begin{pmatrix}h_c&h_s\\h_s&-h_c\end{pmatrix}\right],
 \qquad
 \mu_\pm=-\frac{2\lambda\bar h}{R}\pm\frac{\lambda}{R}\sqrt{h_c^2+h_s^2}.
 \tag{38.5}
$$
这是因为第三十六章的径向积分在 Dirichlet 根上为 $I_m=R^2 J_m'(z)^2/2$，归一化系数为 $(\pi I_m)^{-1/2}$。把 $kJ_m'(z)$ 的平方和 $dS=R\,d\theta$ 带进 (38.2)，再用 $\cos^2 m\theta=(1+\cos 2m\theta)/2$、$\sin^2 m\theta=(1-\cos 2m\theta)/2$ 与 $2\sin m\theta\cos m\theta=\sin 2m\theta$，即得结果。若有其他角向族在同一点重合，则仍可用 (38.2)，但必须把它们并入全矩阵，不可直接套 (38.5)。

例如半轴 $R(1+t)$、$R(1-t)$ 的椭圆有 $h=R\cos 2\theta$。对 $m=1$ 的一个二重谱簇，沿长轴有波腹的 $\cos\theta$ 分支向低频移动，沿短轴的 $\sin\theta$ 分支向高频移动；$\lambda$ 的两个斜率为 $-\lambda,\lambda$。对 $m>1$，这种两瓣变形没有一阶分裂；这并不保证它们在二阶以后仍重合。反过来，给定某一对振型，可以用它的角向次数预知在哪种墙面扰动下最容易观察到分裂。

## 习题

<div data-mb-exercise="ch38-ex01">

**38.1　平移圆心和扩大半径是两件事。** 对刚体平移写出墙面的 $h(\theta)$，说明任一孤立二重 Dirichlet 模态都无一阶移动。再令 $h=b$ 为常数，用精确半径公式核对 (38.5)。

</div>

<div data-mb-exercise="ch38-ex02">

**38.2　从体积项恢复墙面积分。** 对 (38.4) 取散度，列出被本征方程消去的项；再用零边界值说明离开边界以后如何延拓 $V$ 不影响 (38.2)。

</div>

<div data-mb-exercise="ch38-ex03">

**38.3　直接读出哪种形变能分开重频。** 对 $m=3$，取 $h=d(1+3\cos6\theta-4\sin6\theta+2\cos9\theta)$，$d>0$。求两条 $\lambda$ 斜率；如果把第六次成分去掉，会剩什么？

</div>

<div data-mb-exercise="ch38-ex04">

**38.4　旋转墙的变形，频差会变吗。** 若 $h=h_c\cos(2m\theta)+h_s\sin(2m\theta)$ 非零，求得较低一阶斜率的角向振型；说明旋转整个变形为何只转振型而不改斜率。

</div>

<div data-mb-exercise="ch38-ex05">

**38.5　按大小排序后为什么会有尖点。** 对本章的椭圆，写出 $m=1$ 谱簇内较小和较大两条 $\lambda$ 到一阶的表达式，再换算正声速下的角频率间隙。

</div>

[查看习题解答](SOLUTIONS.md#第三十八章)

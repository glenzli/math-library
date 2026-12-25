# 第四十六章　如果允许所有严格正概率态作为中间态，有限步相对熵的最优领先项是什么

第四十三章优化的是固定能谱 Gibbs 状态沿温度轴的分区，第四十四、四十五章比较了该温度路径与整个有限概率空间的 Fisher 测地线。本章改为一个明确的数学问题：从正概率向量 $p$ 到 $q$，允许所有中间概率处在一个固定的内侧单纯形，累计相邻状态之间的有向相对熵。证明最小代价的领先项由端点 Fisher 距离决定，并在等长度测地线方案上求出有向代价的三次局部修正及其积分。允许任意概率态不是固定能谱的热化过程，因而该优化不能未经额外物理假设就称为可实现热耗散。

## 46.1　内侧概率空间上的一致局部二次代价

设有限状态数 $n\ge2$，取 $0<\varepsilon<1/n$，内侧单纯形
$$
 \mathcal P_\varepsilon=\{p_i\ge\varepsilon,\ \sum_{i=1}^n p_i=1\}.
$$
固定 $p,q\in\mathcal P_\varepsilon$。用自然对数定义相对熵
$$
 D(p\mid q)=\sum_i p_i\log(p_i/q_i)
$$
（与前几章记号一致）。给定 $N\ge1$，考察所有 $p_0=p,p_N=q$、$p_1,\ldots,p_{N-1}\in\mathcal P_\varepsilon$ 的序列，记
$$
 C_N=\min\sum_{j=1}^N D(p_{j-1}\mid p_j).
 \tag{46.1}
$$
最小值因内侧单纯形紧且相对熵连续而存在；若 $p=q$，常值序列给零代价。以后主要考虑 $p\ne q$，记 $d=d_F(p,q)>0$。

**引理46.1（一致的相对熵与 Fisher 距离比较）。** 存在仅依赖 $n,\varepsilon$ 的正常数 $a,b,C$，使对 $P,Q\in\mathcal P_\varepsilon$，
$$
 a\,d_F(P,Q)^2\le D(P\mid Q)\le b\,d_F(P,Q)^2,
 \quad
 \left|D(P\mid Q)-\tfrac12 d_F(P,Q)^2\right|
 \le C\,d_F(P,Q)^3 .
 \tag{46.2}
$$

**证明。** 设 $\Delta=Q-P$，令均以概率坐标的欧氏范数记绝对值。对凸函数 $F(P)=\sum P_i\log P_i$，有
$D(P\mid Q)=F(P)-F(Q)-\nabla F(Q)\cdot(P-Q)$。由于从 $P$ 到 $Q$ 的直线都在 $\mathcal P_\varepsilon$ 中，$D^2F=\operatorname{diag}(1/P_i)$ 介于 $I$ 与 $\varepsilon^{-1}I$，Taylor 积分余项给
$\tfrac12|\Delta|^2\le D(P\mid Q)\le(2\varepsilon)^{-1}|\Delta|^2$。

记 $c=|\sqrt Q-\sqrt P|$ 为球面弦长。按分量
$\Delta_i=(\sqrt Q_i+\sqrt P_i)(\sqrt Q_i-\sqrt P_i)$，有 $2\sqrt\varepsilon\,c\le|\Delta|\le2c$。又 $d_F=4\arcsin(c/2)$，在正象限夹角不超过 $\pi/2$，所以 $d_F$ 与 $c$ 有统一的正上下比例界（例如 $2c\le d_F\le\pi c$），前两个二次界随之得到。

当 $|\Delta|$ 小时，利用 $\sum_i\Delta_i=0$、$P_i\ge\varepsilon$ 展开对数及平方根，
$$
 D(P\mid Q)=\frac12\sum_i\frac{\Delta_i^2}{P_i}+O(|\Delta|^3),
 \qquad c^2=\frac14\sum_i\frac{\Delta_i^2}{P_i}+O(|\Delta|^3).
$$
因 $d_F=2c+O(c^3)$，所以 $d_F^2=4c^2+O(c^4)$，得到最后的三次估计，在内侧单纯形上常数一致。对于不够接近的两点，$d_F$ 有固定正下界，而 $D$ 与 $d_F$ 均全局有界，可扩大常数使同一估计对所有点成立。证毕。

## 46.2　领先项是端点距离，而不是某个选定温度路径的长度

**定理46.2（自由中间态的最小代价领先项）。** 对 (46.1)，当 $N\to\infty$，
$$
 C_N=\frac{d_F(p,q)^2}{2N}+O(N^{-3/2}).
 \tag{46.3}
$$

**证明。** 第一，第四十四章 (44.4) 给连接 $p,q$ 的正象限短圆弧；设 $\theta=d/2$，两系数非负且
$$
 \frac{\sin((1-t)\theta)+\sin(t\theta)}{\sin\theta}\ge1
 \quad(0\le t\le1).
$$
因为在 $[0,\theta]$ 上正弦凹，分别有 $\sin(t\theta)\ge t\sin\theta$ 和对另一个系数的同样估计。根坐标端点分量均至少 $\sqrt\varepsilon$，因此整条圆弧也满足 $u_i\ge\sqrt\varepsilon$，对应概率路径处处属于内侧单纯形。取该测地线上的 $N$ 个等 Fisher 长度步，每步端点距离为 $d/N$，由 (46.2) 得总成本 $d^2/(2N)+O(N^{-2})$，故 $C_N=O(N^{-1})$ 且有精确到该阶的上界。

第二，对任一实现最小值的序列，令 $d_j=d_F(p_{j-1},p_j)$。由 (46.2) 第一式有
$\sum_jd_j^2\le C_N/a=O(N^{-1})$，故 $\max_j d_j=O(N^{-1/2})$。使用最后的三次界，
$$
 C_N\ge\tfrac12\sum_jd_j^2-C\sum_jd_j^3
      \ge\tfrac12\sum_jd_j^2-O(N^{-3/2}),
$$
其中 $\sum_jd_j^3\le(\max_jd_j)\sum_jd_j^2=O(N^{-3/2})$。最后，Fisher 距离的三角不等式给 $\sum_jd_j\ge d$，再由 Cauchy–Schwarz，$\sum_j d_j^2\ge d^2/N$。上下界合并得到 (46.3)。证毕。

这个证明不需要先假定最优路径是测地线，也没有宣称对有限 $N$ 每个真正最优序列都严格位于短圆弧上。对端点为 Gibbs 分布的情况，若只允许调整一个固定能谱上的反温度，则第四十三章控制领先项的是 Gibbs 自身的长度 $L$；在此允许不同的中间状态，领先项变为 $d^2/(2N)$。由定理44.4，当至少存在三个不同能级且温度端点不同，$d<L$，这正好量化两个不同数学优化问题的差异。不过 (46.3) 的误差界较第四十三章的二阶展开弱，不能从它直接识别自由路径真正最优值的二阶系数。

## 46.3　任意单位 Fisher 速度路径的有向三阶项

现在在一个固定严格正的光滑概率路径上研究一步代价。用 Fisher 弧长 $s$ 参数化，使
$$
 \sum_i p_i'(s)^2/p_i(s)=1.
$$
假设路径至少 $C^4$，且所有概率在考虑的紧弧长区间上有正常数下界。令 $P=p(s)$、$Q=p(s+h)$，$h>0$ 小。为简记以下导数均取起点 $s$。

**命题46.3（有向相对熵的三次系数）。**
$$
 D(p(s)\mid p(s+h))
 =\frac{h^2}{2}+k(s)h^3+O(h^4),\qquad
 k(s)=-\frac1{12}\sum_i\frac{p_i'(s)^3}{p_i(s)^2}.
 \tag{46.4}
$$
反向一步 $D(p(s+h)\mid p(s))$ 则为 $h^2/2-k(s)h^3+O(h^4)$。余项一致于固定路径的紧弧段。

**证明。** 令 $\Delta_i=p_i(s+h)-p_i(s)$。对 $-\log(1+\Delta_i/p_i)$ 展开，乘 $p_i$ 求和；一阶项 $-\sum_i\Delta_i$ 恰零，故
$$
 D(P\mid Q)
   =\frac12\sum_i\frac{\Delta_i^2}{p_i}
       -\frac13\sum_i\frac{\Delta_i^3}{p_i^2}+O(h^4)
   =\frac{h^2}{2}
       +h^3\left(\frac12\sum_i\frac{p_i'p_i''}{p_i}
                  -\frac13\sum_i\frac{p_i'^3}{p_i^2}\right)+O(h^4).
$$
因单位 Fisher 速度恒等式，对它求导有
$2\sum_i p_i'p_i''/p_i=\sum_i p_i'^3/p_i^2$，代入得 (46.4)。反向一步可在 $s+h$ 处沿反向弧长参数作相同展开：导数变号所以三次系数为 $-k(s+h)$，而 $k(s+h)=k(s)+O(h)$。一致余项来自光滑性和概率正下界。证毕。

若路径来自固定 Gibbs 温度变化，$p_i'=-X_i p_i/\sqrt V$（这里是 Fisher 弧长导数），所以 $k=M_3/(12V^{3/2})=-V'(\beta)/(12V^{3/2})$，恰恢复 (43.1)。有向相对熵之所以出现三次项，是因为交换起终态本身不保持代价。对称组合 $(D(P\mid Q)+D(Q\mid P))/2$ 的三次项则完全抵消。

## 46.4　等长短圆弧上的积分修正可以显式计算

沿从 $p$ 到 $q$ 的 Fisher 最短路径，以 Fisher 弧长 $s\in[0,d]$ 参数化。取 $\theta=d/2$、$u_0=\sqrt p$，令 $v=(\sqrt q-\cos\theta\,u_0)/\sin\theta$，则 $|v|=1$、$v\perp u_0$。路径可写为
$$
 u(s)=u_0\cos(s/2)+v\sin(s/2),\qquad p(s)_i=u_i(s)^2.
 \tag{46.5}
$$
这里写 $p(s)$ 表示路径上的概率向量，端点仍是 $p,q$。每个分量严格正；并有 $u_i''=-u_i/4$，所以 $C_i=u_i'^2+u_i^2/4=(u_{0i}^2+v_i^2)/4$ 是常数。又从 $p_i'=2u_iu_i'$ 可得 (46.4) 的三次系数
$$
 k(s)=-\frac23\sum_i\frac{u_i'^3}{u_i}.
$$
由 $u_i'^2=C_i-u_i^2/4$，计算
$$
 \int_0^d\frac{u_i'^3}{u_i}ds
   =C_i\log\frac{u_i(d)}{u_i(0)}
       -\frac{u_i(d)^2-u_i(0)^2}{8}.
$$
后一项对 $i$ 求和为零，故
$$
 \int_0^d k(s)ds
 =-\frac1{12}\sum_i (u_{0i}^2+v_i^2)\log\frac{q_i}{p_i}.
 \tag{46.6}
$$
权重 $u_{0i}^2+v_i^2$ 之和为二，是测地线所在二维平面的正交投影的对角元；反转路径并不改变该平面，因此这些权重也保持不变。

**定理46.4（等 Fisher 长度测地线方案的二阶修正）。** 记 $C_N^{\rm arc}$ 为 (46.1) 中沿 (46.5) 等长分成 $N$ 步的总成本。当 $p\ne q$，
$$
 C_N^{\rm arc}
 =\frac{d^2}{2N}
    -\frac{d^2}{12N^2}\sum_i (u_{0i}^2+v_i^2)\log(q_i/p_i)
    +O(N^{-3}).
 \tag{46.7}
$$
反向等长方案的二阶项变号；对两方向等权平均时，二阶项为零。

**证明。** 每步 Fisher 长度 $h=d/N$，代 (46.4) 逐项求和：二次项 $Nh^2/2=d^2/(2N)$，三次项 $h^3\sum_{j=0}^{N-1}k(jh)=h^2\int_0^d k(s)ds+O(h^3)$，其中积分误差由 $k$ 的有界一阶导数控制。四阶余项总和为 $O(Nh^4)=O(N^{-3})$。代 (46.6) 即得。反转路径保持投影对角元而交换 $p,q$，因而对数项变号。证毕。

由于 $C_N$ 是全部内侧路径的最小值，所以 $C_N\le C_N^{\rm arc}$。定理46.4 提供一个二阶精确的可行方案及上界，而不是全路径最小值的二阶展开；若要证明后者还需要控制真正最优序列的偏离测地线程度和步长规则性。两级 Gibbs 情形下，本方案恰处于原温度路径上，但内侧单纯形优化允许更多中间态，仍须保持这两个问题的约束区别。

## 习题

<div data-mb-exercise="ch46-ex01">

**练习 46.1。** 证明第四十四章的正弦插值短弧上每一概率分量都至少为两个端点相应概率分量的最小值。解释定理46.2 中为什么不必额外假设短圆弧留在内侧单纯形。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2。** 对单位 Fisher 速度路径重新推导 (46.4)，并说明若交换相邻状态为什么局部三次系数变号。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3。** 取两个 Bernoulli 概率向量 $p=(3/4,1/4)$、$q=(1/2,1/2)$，求 $d_F(p,q)$ 和 (46.7) 中 $N^{-2}$ 项的系数。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4。** 对任意有限正概率向量 $p,q$ 在等长短弧方案上，求累计对称代价 $\sum_j[D(p_{j-1}\mid p_j)+D(p_j\mid p_{j-1})]/2$ 的渐近展开至 $N^{-2}$ 阶。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5。** 在两个不同能级的 Gibbs 模型中，端点为 $p_A,p_B$（$A<B$）。证明等长短弧方案的 (46.7) 与第四十三章等热力学长度分区的二阶修正一致，使用能级分组概率来表达。

</div>

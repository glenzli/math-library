# 第三十三章　两个高斯混沌相乘，哪些指标被缩并掉了

同一阶的高斯混沌在 Mehler 平均下以同样速度衰减；但是直接相乘，结果一般不再只留在原来的阶。乘积中有些高斯坐标被成对消去，让较低的阶重新出现。本章从一个生成函数把每一种配对的系数算出来，再证明第四矩超过高斯值的部分由哪些平方范数构成。这个量以后可以直接用来判断正态近似。

## 33.1　用对称张量记录阶数，不重数重复指标

取实可分 Hilbert 空间 $H$，基为 $(e_i)$，并令 $G_i$ 为独立标准高斯。对 $u\in H$ 写 $W(u)=\sum_i\langle u,e_i\rangle G_i$（按 $L^2$ 收敛）。沿用第 15 章未归一化的 Hermite 多项式 $H_j$。对 $\sum_i \alpha_i=q$ 的一个对称基张量
$$
 E_\alpha=\operatorname{Sym}\left(\bigotimes_i e_i^{\otimes\alpha_i}\right)
$$
，定义 $I_q(E_\alpha)=\prod_i H_{\alpha_i}(G_i)$；$I_0$ 在常数上为恒等映射。对称化是对坐标置换取平均。$E_\alpha$ 的平方范数是 $\alpha!/q!$，而它对应的 Hermite 乘积的平方期望是 $\alpha!=\prod_i\alpha_i!$。因此 $I_q$ 线性延拓到 $H^{\odot q}$ 后满足 $E I_q(f)I_q(g)=q!\langle f,g\rangle$，并恰好给第 $q$ 阶混沌。

对 $f\in H^{\odot p}$、$g\in H^{\odot q}$，定义 $f\otimes_r g$ 为在 $r$ 对坐标指标上作内积求和，其余 $p+q-2r$ 个坐标保留。记 $f\widetilde\otimes_r g$ 为再对这些剩余坐标对称化的结果。$r=0$ 时只是外积，$r=p=q$ 时为标量内积。Cauchy–Schwarz 给 $\|f\otimes_r g\|\le\|f\|\|g\|$，故可从有限坐标延拓。

## 33.2　乘积公式的系数是选位置、再配对

**定理 33.1（Wiener 混沌乘积公式）。** 对任意上述 $f,g$，
$$
 I_p(f)I_q(g)=\sum_{r=0}^{\min(p,q)}
    r!\binom pr\binom qr\, I_{p+q-2r}(f\widetilde\otimes_r g).
 \tag{33.1}
$$

**证明。** 先取 $f=u^{\otimes p},g=v^{\otimes q}$。由 Hermite 生成函数，
$$
 \sum_{j\ge0}\frac{t^j}{j!}I_j(u^{\otimes j})
 =\exp(tW(u)-t^2\|u\|^2/2).
$$
将两份这样的指数相乘，写成参数 $tu+sv$ 的同型指数，另乘 $e^{ts\langle u,v\rangle}$。要取 $t^p s^q$ 项，从这个额外指数取 $r$ 次交叉项，剩下 $p-r$ 个 $u$ 和 $q-r$ 个 $v$ 在同一对称张量上；乘回 $p!q!$ 后得到 $r!\binom pr\binom qr$。有限维对称张量由纯幂张量线性张成（用极化恒等式），双线性给有限维情形。再用第 16 章的定阶超收缩把各 $I_p,I_q$ 的有限坐标逼近从 $L^2$ 提升到 $L^4$，两者乘积在 $L^2$ 中收敛；右侧各缩并项连续，故得到无限维公式。

例如 $p=q=1$ 时，
$W(u)W(v)=I_2(u\widetilde\otimes v)+\langle u,v\rangle$。
乘积多出的常数项恰来自把两个指标缩并，便是两变量的协方差。

## 33.3　第四矩的额外部分是非负的缩并能量

**定理 33.2（缩并平方和）。** 设 $F=I_q(f)$、$q\ge1$，$V=E F^2=q!\|f\|^2$。则
$$
 \begin{aligned}
 E F^4-3V^2
 ={}&(q!)^2\sum_{r=1}^{q-1}\binom qr^2\|f\otimes_r f\|^2\\
    &+\sum_{r=1}^{q-1}(2q-2r)!\,[r!\binom qr^2]^2
                              \|f\widetilde\otimes_r f\|^2 .
 \end{aligned}
 \tag{33.2}
$$
因此在固定阶下，第四矩差趋零，当且仅当全部非平凡的 $\|f\otimes_r f\|$ 趋零。$q\ge2$ 时，非零的 $F$ 不可能恰为正态。

**证明。** 将（33.1）用于 $F^2$，不同阶正交，故 $EF^4$ 为各层平方范数之和。最底的 $r=q$ 项给 $V^2$；最顶的 $r=0$ 项用对称化计数：
$$
 (2q)!\|f\widetilde\otimes_0 f\|^2
   =(q!)^2 \sum_{r=0}^q \binom qr^2\|f\otimes_r f\|^2 .
$$
这是将 $\langle f\otimes f,\operatorname{Sym}(f\otimes f)\rangle$ 按有多少指标从第一份 $f$ 换到第二份分组。换 $r$ 个指标时，两组各选 $r$ 个，再分别给两组的 $q$ 个位置排序，故有 $(q!)^2\binom qr^2$ 个置换；写成指标求和，每组内积等于相应缩并的平方范数。两端 $r=0,q$ 都给 $V^2$，加上最底层就是 $3V^2$，其余项留下（33.2）。全部结论可从有限坐标式通过连续性延拓。对称化是收缩，因此所有未对称缩并趋零足以让右边趋零；反向由第一行的正系数得到。若 $q\ge2$ 且 $f\ne0$，$f\otimes_{q-1}f$ 是一个非零的 Gram 算子，因为其迹是 $\|f\|^2>0$，所以第四矩差严格正。$q=1$ 的两个和都为空，当然确为高斯。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

取标准正态 $G$。由（33.1）算 $H_2(G)^2$ 的 Hermite 展开，并检查相同公式如何由普通多项式展开得到。

</div>

<div data-mb-exercise="ch33-ex02">

设 $F=\sum_{j=1}^m\lambda_j(G_j^2-1)$。求它的方差与第四矩差，并用二阶对称张量缩并公式独立核对。

</div>

<div data-mb-exercise="ch33-ex03">

当 $q=3$ 且 $f=u^{\otimes3}$、$\|u\|=1$ 时，用（33.1）算 $E H_3(G)^4$。再用（33.2）核对第四矩差。

</div>

<div data-mb-exercise="ch33-ex04">

把张量的剩余坐标记成两个多重指标，给出 $\|f\otimes_r g\|\le\|f\|\|g\|$ 的逐指标证明。说明对称化为什么不增加范数。

</div>

<div data-mb-exercise="ch33-ex05">

令 $f_m=(2m)^{-1/2}\sum_{i=1}^m e_i\otimes e_i$，求 $I_2(f_m)$ 的方差与第一缩并范数。用本章结论判断第四矩的极限。

</div>

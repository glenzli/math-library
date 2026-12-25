# 第四十九章　构形空间本身是 Lie 群时，怎样用离散作用量约化出余伴随步

第七章从普通两点离散作用量推出辛性，第四十八章则借助正则变量约化出 Lie–Poisson 数值步。若构形空间本身是 Lie 群，两种方法可以结合起来。本章从相邻两个群元素的增量出发，区分动量在增量两端的不同表示，推导离散变分方程、余伴随轨道保持和完整的 Poisson 约化。这里不需要假设全局坐标存在。

## 49.1 增量与两端余向量

设 $G$ 为有限维实 Lie 群，Lie 代数为 $\mathfrak g$，使用矩阵群记号（一般群以左、右平移微分解释同样的公式）。给定一个光滑函数 $\ell_h:G\to\mathbb R$，非零步长 $h$ 是参数。取两点离散 Lagrange 函数

$$
 L_d^h(g,g')=\ell_h(F),\qquad F=g^{-1}g' .
 \tag{49.1}
$$

这对同时左乘同一个群元素不变。注意同一点 $F$ 的微分可以用两种群平移转换成代数对偶上的元素：

$$
 \mu(F)(\xi)=d\ell_h(F)[\xi F],\qquad
 \nu(F)(\xi)=d\ell_h(F)[F\xi],\qquad \xi\in\mathfrak g.
 \tag{49.2}
$$

因为 $F\xi=(\operatorname{Ad}_F\xi)F$，有

$$
 \boxed{\nu(F)=\mu(F)\circ\operatorname{Ad}_F.}
 \tag{49.3}
$$

这里直接使用余向量与 $\operatorname{Ad}_F$ 的复合，不受不同书籍中余伴随记号是否含逆元的区别影响。一般 $\mu$ 与 $\nu$ 不相等。

## 49.2 两端点同时变分

令 $F_k=g_k^{-1}g_{k+1}$，固定序列两端 $g_0,g_N$。写 $\delta g_k=g_k\xi_k$，其中 $\xi_0=\xi_N=0$。求逆微分给

$$
 \delta F_k=-\xi_kF_k+F_k\xi_{k+1}.
 \tag{49.4}
$$

于是离散作用量的变分为

$$
 \begin{aligned}
 \delta S_d
 &=\sum_{k=0}^{N-1}\bigl(-\mu(F_k)(\xi_k)+\nu(F_k)(\xi_{k+1})\bigr)\\
 &=\sum_{k=1}^{N-1}(\nu(F_{k-1})-\mu(F_k))(\xi_k).
 \end{aligned}
$$

内部变分独立任意，驻值条件恰为 $\mu(F_k)=\nu(F_{k-1})$，即相邻两条边在交点给出的动量一致。令 $m_k=\mu(F_k)$、$m_{k+1}=\nu(F_k)$，可写成一步更新：

$$
 \boxed{\mu(F_k)=m_k,\qquad
        g_{k+1}=g_kF_k,\qquad
        m_{k+1}=m_k\circ\operatorname{Ad}_{F_k}.}
 \tag{49.5}
$$

若映射 $F\mapsto\mu(F)$ 局部可逆，第一式有局部单值解；逆函数定理不保证整个群上任意大步长下唯一。后一动量关系精确保证 $m_k$ 留在初始值的余伴随轨道上。还有空间形式的动量

$$
 M_k=m_k\circ\operatorname{Ad}_{g_k^{-1}}
$$

严格保持，因为 $\operatorname{Ad}_{F_k}\operatorname{Ad}_{(g_kF_k)^{-1}}=\operatorname{Ad}_{g_k^{-1}}$。两种动量保持都是代数等式，并非仅到某个阶数近似成立。

## 49.3 离散 Legendre 变换与辛性

**定理 49.1。** 在 $F\mapsto\mu(F)$ 局部可逆的分支上，(49.5) 是 $T^*G$ 上的局部辛映射，其中 $(g,m)$ 为左平凡化坐标。

**证明。** 令 $\theta$ 为 $T^*G$ 的正则一形式，即
$\theta_{(g,m)}(\delta g,\delta m)=m(g^{-1}\delta g)$，辛形式为 $\omega=-d\theta$。定义两端 Legendre 映射

$$
 {\cal F}^-(g,g')=(g,-D_1L_d^h),\qquad
 {\cal F}^+(g,g')=(g',D_2L_d^h).
$$

由 (49.4) 的两个独立端点变分，在左平凡化下两映射分别为 $(g,\mu(F))$ 和 $(g',\nu(F))$。根据正则一形式定义，

$$
 (\mathcal F^+)^*\theta-(\mathcal F^-)^*\theta=d L_d^h.
 \tag{49.6}
$$

外微分后两端拉回的 $\omega$ 相同。由于正则假设，$\mathcal F^-$ 在局部是微分同胚，故映射 $\Phi_h=\mathcal F^+\circ(\mathcal F^-)^{-1}$ 满足 $\Phi_h^*\omega=\omega$。非退化性也给出 $D\Phi_h$ 可逆，因此为局部辛映射。证毕。

这与轨道保持使用的是不同的论证。随意指定一个依赖动量的群元素来执行余伴随更新，仍可能保持轨道，却不能跳过离散生成函数等式 (49.6) 来断言保持原辛结构。

## 49.4 从正则括号推导负 Lie–Poisson 括号

在左平凡化的切空间，将两个变分分别记为 $(\xi,\alpha)$ 和 $(\eta,\beta)$，其中第一分量来自群、第二分量来自动量，则

$$
 \omega((\xi,\alpha),(\eta,\beta))
     =\beta(\xi)-\alpha(\eta)+m([\xi,\eta]).
 \tag{49.7}
$$

事实上，$d\theta$ 在动量方向的导数给 $\alpha(\eta)-\beta(\xi)$；对两个左不变群方向，微分外积的括号项给 $-m([\xi,\eta])$；取负号即为 (49.7)。

给定 $H:\mathfrak g^*\to\mathbb R$，将它拉回到 $T^*G$。定义 $\nabla H(m)\in\mathfrak g$ 满足 $dH(m)[\beta]=\beta(\nabla H(m))$。按 $\iota_{X_H}\omega=dH$ 约定，在 (49.7) 对各个 $\eta,\beta$ 比较，得到 Hamilton 向量场

$$
 \xi=\nabla H(m),\qquad
 \alpha(\eta)=m([\nabla H(m),\eta]).
$$

因此函数 $K(m)$ 沿这个场的导数是

$$
 \boxed{\{K,H\}_-(m)=-m([\nabla K(m),\nabla H(m)]).}
 \tag{49.8}
$$

投影 $\pi(g,m)=m$ 把正则 Poisson 括号送到上述负 Lie–Poisson 括号。反对称性显然；Jacobi 恒等式可将三项拉回满射 $\pi$，重复使用括号拉回等式，变成正则 Jacobi 恒等式，从而成立。负号来自左平凡化和 Hamilton 约定，换用右平凡化符号会变化。

**定理 49.2。** 定理 49.1 所考虑的局部动量更新 $\phi_h(m)=m\circ\operatorname{Ad}_{F(m)}$ 是 Poisson 映射，并在各余伴随轨道的正则辛结构上为局部辛映射。

**证明。** 选定的 $F(m)$ 只依赖于动量，故 $\pi\Phi_h=\phi_h\pi$。对任意两个函数将括号保持等式拉回 $\pi$，根据 (49.8) 改写为 $\Phi_h$ 保持正则括号，后者由定理 49.1 成立；满射性推出约化等式。括号的辛叶为余伴随轨道，因为在任意点 Hamilton 切向量 $\alpha(\eta)=m([\nabla H,\eta])$ 张成无穷小余伴随作用的切空间，括号限制在叶上非退化。由 (49.5) 轨道保持，在叶上取保持的非退化双向量的逆，便得到辛形式保持。证毕。

## 49.5 交换群与对称性

在加法群 $G=\mathbb R^d$ 中，所有 $\operatorname{Ad}$ 为恒等。因此 $\ell_h(F)=F^TAF/(2h)$（$A$ 对称正定）给 $\mu=\nu=AF/h$ 与 $F=hA^{-1}m_k$，最终 $g_{k+1}=g_k+hA^{-1}m_k,m_{k+1}=m_k$。这恰是二次 Hamilton 函数 $m^TA^{-1}m/2$ 的精确平移流，核对了步长和动量符号。

若离散函数满足

$$
 \ell_{-h}(F^{-1})=-\ell_h(F),
 \tag{49.9}
$$

则把两端点交换并取反步长，所得两点 Lagrange 函数为原函数的负值。分别对两端点微分，反向边的初动量恰是原边的末动量、反向边的末动量恰是原边的初动量。于是对应的局部正则分支给 $\Phi_{-h}=\Phi_h^{-1}$。时间对称是额外的条件，不是一般左不变离散函数都满足的性质。下一章将使用一个特殊的迹函数实现该条件，同时借谱参数获得额外守恒量。

## 习题

<div data-mb-exercise="ch49-ex01">

**练习 49.1。** 在 $GL(n,\mathbb R)$ 上取 $\ell(F)=\operatorname{tr}(CF)$，用迹配对写出 $\mu,\nu$ 的矩阵表示，核对 (49.3)。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2。** 对 $SO(3)$，使用向量叉乘识别 Lie 代数，并用点积识别对偶，把 (49.5) 的空间动量和动量更新写成三维向量关系，证明空间动量在任意步数后仍不变。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3。** 在一维加法群上取 $\ell_h(F)=F^2/(2h)+\gamma F$，其中 $\gamma$ 为常数。求构形步及动量更新，检验对称性并解释边界项对 Legendre 动量的影响。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4。** 在 $\mathfrak{so}(3)^*\cong\mathbb R^3$ 上用叉乘作 Lie 括号，计算 $\{m_1,m_2\}_-$，并证明 $\|m\|^2$ 是 Casimir。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5。** 在 (49.9) 的假设下，对逆增量分别作左、右平移微分，直接验证逆步的两端动量恰好交换，说明为何需要选定分支。

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)

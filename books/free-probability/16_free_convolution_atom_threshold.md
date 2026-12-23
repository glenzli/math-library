# 第十六章　两份谱各有一个原子，相加后还剩多少

两枚离散硬币的独立和，仍是一张有限的概率表；同样的两个边际若是自由的，结果却可能一个原子也不剩。自由卷积留下一个原子，不靠两份概率相乘，而要看它们相加后是否超过一。超过的那一截就是新原子的质量。本章从上一章常规的复固定点出发，把它缩放到实轴附近。必要性看的是一根竖直探针在原子处怎样发散；充分性则要证明附近真的有一个满足方程的分支。两处都须保留趋近的方向，否则即使猜对质量公式，也不能确定读到的是哪个边界点。

## 16.1　先测到正质量，再把它拆回去

设 $\mu,\nu$ 是紧支撑实概率测度，$\rho=\mu\boxplus\nu$。对任意实概率测度 $\eta$、实点 $a$ 及 $y\downarrow0$，
$$
iy\,G_\eta(a+iy)\longrightarrow \eta(\{a\}).
\tag{16.1}
$$
因为积分内的 $iy/(a+iy-x)$ 模长至多一，并在 $x\ne a$ 时趋于零。这是原子读数，不是点态密度读数。同样的支配收敛给出一个稍灵活的版本：如果 $v_j=\Im w_j>0$、$w_j\to a$，则
$$
iv_jG_\eta(w_j)
=\eta(\{a\})\frac{iv_j}{w_j-a}+o(1).
\tag{16.2}
$$
这里并没有规定 $w_j$ 是竖直逼近，也不能省掉右边的角度因子。

**命题 16.1（正质量的必要拆分）。** 若 $\rho(\{c\})=m>0$，则存在唯一一对实数 $a,b$ 满足 $a+b=c$、$\alpha=\mu(\{a\})>0$、$\beta=\nu(\{b\})>0$、$\alpha+\beta>1$，并且 $m=\alpha+\beta-1$。这时沿竖直线的次从属点满足
$$
\frac{\omega_\mu(c+iy)-a}{iy}\longrightarrow\frac{\alpha}{m},\qquad
\frac{\omega_\nu(c+iy)-b}{iy}\longrightarrow\frac{\beta}{m}.
\tag{16.3}
$$

**证明。** 用[定理 15.3](15_additive_subordination_fixed_points.md)，记 $w_\mu=\omega_\mu(c+iy)$、$w_\nu=\omega_\nu(c+iy)$。由 (16.1) 有 $F_\rho(c+iy)/(iy)\to1/m$。设 $v_\mu=\Im w_\mu$、$v_\nu=\Im w_\nu$。次从属恒等式推出
$$
v_\mu,v_\nu\ge y,\qquad (v_\mu+v_\nu)/y\longrightarrow 1+1/m.
$$
两次从属点的实部有界：若 $\Re w_\mu$ 离紧支撑区间任意远，则 $|G_\mu(w_\mu)|$ 必趋向零，这与 $G_\mu(w_\mu)=G_\rho(c+iy)$ 的模趋于无穷相矛盾；$\nu$ 同理。于是从任意 $y_j\downarrow0$ 可取子列，使 $w_\mu\to a,\ w_\nu\to b$ 是实数，$v_\mu/y\to s_\mu\ge1,\ v_\nu/y\to s_\nu\ge1$。由 $w_\mu+w_\nu=c+iy+F_\rho(c+iy)$ 得 $a+b=c$。

由 (16.2) 及次从属，$iv_\mu G_\mu(w_\mu)\to m s_\mu>0$，所以 $\alpha>0$，而角度因子 $B=iv_\mu/(w_\mu-a)$ 趋于正实数 $m s_\mu/\alpha$。对每个 $y$，$\Re B=|B|^2$，故这个正实数只能是一。于是 $\alpha=m s_\mu$，且 $(\Re w_\mu-a)/v_\mu\to0$。同理 $\beta=m s_\nu$，得到 $\alpha+\beta=m+1$ 及 (16.3) 的子列结论。若另一对 $(a',b')$ 也分解 $c$ 且质量和大于一，不同就意味着 $a'\ne a$ 且 $b'\ne b$。两对质量之和将大于二，却分别受 $\mu$ 和 $\nu$ 各自总质量一的限制，矛盾。因而所有子列提取的极限相同，得到全极限 (16.3)。

## 16.2　超过一的质量为什么一定留下

**定理 16.2（自由卷积的原子阈值）。** 对原子的任一候选对 $a,b$，若 $\alpha=\mu(\{a\})$ 与 $\beta=\nu(\{b\})$ 满足 $\alpha+\beta>1$，则
$$
(\mu\boxplus\nu)(\{a+b\})=\alpha+\beta-1.
\tag{16.4}
$$
每个卷积原子都以这种方式出现。特别地，若任一输入无原子，则卷积也无原子。

**证明。** 只须证明充分性。设 $c=a+b$，$m=\alpha+\beta-1>0$，令 $r_\mu=(1-\alpha)/\alpha$、$r_\nu=(1-\beta)/\beta$。对任一紧集 $K\subset\{\Re A>0\}$，有
$$
iy A\,G_\mu(a+iy A)\longrightarrow\alpha
\quad\text{在 }A\in K\text{ 上一致}.
$$
确实，积分核的模长在 $K$ 上可由 $\sup_{A\in K}|A|/\Re A$ 控制；对固定 $x\ne a$，它一致趋零，而在 $x=a$ 恒为一。对取上确界后的误差使用支配收敛即得。因此在这些紧集上
$$
h_\mu(a+iy A)=-a+iy\bigl(r_\mu A+o(1)\bigr),
\tag{16.5}
$$
其中误差一致；$\nu$ 在 $b$ 附近也同样成立。

取 $z=c+iy$。若尝试 $w_\mu=a+iy A$，则下一次读数 $z+h_\mu(w_\mu)$ 等于 $b+iy(1+r_\mu A+o(1))$。因 $\Re(1+r_\mu A)\ge1$，这个内层代入对固定紧集里的 $A$ 仍处于右半平面的一个紧集，可再用 (16.5)。所以把 (15.2) 重新缩放，得到的解析映射在这些紧集上满足
$$
\Phi_y(A):=\frac{f_{c+iy}(a+iy A)-a}{iy}
\longrightarrow 1+r_\nu+r_\mu r_\nu A .
\tag{16.6}
$$
因 $\alpha+\beta>1$，有 $r_\mu r_\nu<1$。右侧唯一不动点为 $A_*=(1+r_\nu)/(1-r_\mu r_\nu)=\alpha/m>0$。取以 $A_*$ 为中心、半径小于 $A_*/2$ 的圆盘。在圆周上，$\Phi_y(A)-A$ 一致逼近 $(r_\mu r_\nu-1)(A-A_*)$；后者的模长有正的下界。因此 Rouché 定理给圆盘内的固定点。它对应 $\mathbb H$ 内的 $w_\mu$，由定理 15.3 知只能是真正的次从属点。圆盘可取任意小，故 $\omega_\mu(c+iy)=a+iy(A_*+o(1))$。再由 $G_\mu(\omega_\mu)=G_\rho$ 得 $iyG_\rho(c+iy)\to\alpha/A_*=m$，用 (16.1) 即是 (16.4)。

恰好 $\alpha+\beta=1$ 时，(16.6) 的线性系数等于一，这个证明不会产生边界不动点。命题 16.1 同时说明，此候选对不能贡献正原子；若同一 $c$ 还有别的拆分，则还须分别检查。

## 16.3　原子消失不是谱隙出现

**例 16.3（两种卷积不做同一种计数）。** 令 $\beta=(\delta_{-1}+\delta_1)/2$。独立实数和给经典卷积 $\tfrac14\delta_{-2}+\tfrac12\delta_0+\tfrac14\delta_2$；自由卷积的任何候选对质量都只加到一，没有原子。更具体地，$\beta\boxplus\beta$ 是[第八章习题](08_r_transform_and_free_convolution.md)中的反正弦谱，密度在 $(-2,2)$ 内为 $1/(\pi\sqrt{4-x^2})$。在 $2$ 处没原子，密度仍可在靠近 $2$ 时趋于无穷。这也提醒我们，排除原子不等于证明绝对连续；本章没有分析一般卷积的连续部分。

**例 16.4（反复加入同一边际）。** 对整数 $n\ge2$，$\mu$ 的原子 $a$ 若质量 $\alpha>1-1/n$，则 $n$ 份自由和在 $na$ 处的原子质量为 $n\alpha-(n-1)$，且这些是全部原子。反复用定理 16.2 拆开 $n$ 次卷积，任何原子都对应着 $n$ 个输入原子，其质量总和超过 $n-1$。若其中两个取不同的原子位置，它们的质量合计至多一，其余每项至多一，合计不超过 $n-1$。因此必须每次取同一原子。反过来若 $\alpha>1-1/n$，便对每步 $k\le n$ 都有 $k\alpha-(k-1)>0$，所以可以连续应用质量公式。

原子定理及一般不紧支撑情形的讨论见 [Bercovici 与 Voiculescu（1998）](https://link.springer.com/chapter/10.1007/978-3-0348-8779-3_3)。本章证明只使用紧支撑的次从属定理和上面的边界缩放。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 取 $\mu=\tfrac7{10}\delta_0+\tfrac3{10}\delta_1$、$\nu=\tfrac14\delta_0+\tfrac34\delta_1$。列出自由和的全部原子及其质量，与经典独立和比较。能否只用本章给剩余自由质量指定密度？

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 用 $\beta\boxplus\beta$ 的 $G(z)=1/\sqrt{z^2-4}$（无穷远分支）计算 $|G(2+iy)|$ 的量级和 $|iyG(2+iy)|$ 的极限。解释为什么这和端点无原子相符。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 对 $\eta=\delta_a$，计算沿 $w=a+\sqrt y+iy$ 趋向 $a$ 时的 $iyG_\eta(w)$，与沿 $w=a+iy$ 比较。对二者分别计算 $(w-a)G_\eta(w)$，说明 (16.2) 为何不能省掉角度因子。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 若 $\mu=\tfrac45\delta_0+\tfrac15\delta_1$，对 $1\le n\le6$ 写出 $n$ 份自由和的所有原子。换作独立实数和呢？

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 设 $\mu$ 在 $a=2$ 处的原子质量是 $3/4$，$\nu$ 在 $b=-1$ 处的原子质量是 $3/5$。求卷积在 $1$ 的原子质量与两条次从属函数在 $1+iy$ 附近的虚部斜率，核对它们的和。它们的斜率是否依赖于两份谱剩余质量放在哪里？

</div>

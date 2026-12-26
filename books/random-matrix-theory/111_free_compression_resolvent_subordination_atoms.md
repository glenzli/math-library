# 第一百一十一章　自由压缩的预解式从属：唯一上半平面分支与原子存留

上一章给出自由压缩 R 变换的精确缩放。因为 R 变换一开始只在无穷远附近具有反函数含义，计算任意固定复数处的柯西变换还需要识别其正确的解析分支。本章将从自由压缩推导一个可以在整个上半平面使用的从属式，证明其解唯一，并用这个全局方程与有限维交集维数的下界准确计算原谱原子经压缩后是否存留。

## 111.1　从局部反函数得到全局从属式

令紧支撑 $\mu$ 为 Hermitian 原谱，$t\in(0,1]$ 为固定压缩比例，$\nu=\mathcal C_t\mu$。对一般实轴概率测度 $\lambda$ 定义
$$
G_\lambda(z)=\int_{\mathbb R}(z-x)^{-1}d\lambda(x)\qquad(z\in\mathbb C^+).
$$
其中 $\mathbb C^+=\{z:\operatorname{Im}z>0\}$。$G_\lambda$ 解析且虚部严格负，因积分中每项的虚部是 $-\operatorname{Im}z/|z-x|^2$，所以 $G_\lambda$ 不在上半平面取零值。

**定理 111.1（自由压缩的从属方程）。** 对 $z\in\mathbb C^+$，定义
$$
\omega(z)=z+\frac{1-t}{tG_\nu(z)}.
\tag{111.1}
$$
则 $\omega(z)\in\mathbb C^+$，且
$$
G_\mu(\omega(z))=tG_\nu(z),\qquad
\omega(z)=z+\frac{1-t}{G_\mu(\omega(z))}.
\tag{111.2}
$$
特别当 $t<1$，$\operatorname{Im}\omega(z)>\operatorname{Im}z$。

**证明。** 由 $G_\nu$ 虚部严格负，其倒数虚部严格正，故 $\omega$ 的解析性与值域直接由 (111.1) 得到。由 (100.4)、(110.2)，在 $|z|$ 足够大且处于上半平面时，
$$
z=\frac1{G_\nu(z)}+\mathcal R_\mu(tG_\nu(z)),
$$
所以
$$
\omega(z)=\frac1{tG_\nu(z)}+\mathcal R_\mu(tG_\nu(z)).
$$
由命题 100.3，右式正是 $G_\mu$ 在无穷远处分支的复合逆作用于 $tG_\nu(z)$；由于 $G_\nu(z)\sim1/z$，该参数落入局部逆的定义邻域，得到 $G_\mu(\omega(z))=tG_\nu(z)$。两边作为 $z$ 的函数在整个上半平面解析，因 $\omega$ 始终取值于上半平面。恒等定理于是将这个等式延伸到全域。再代回 (111.1)，即得第二个固定点方程。$t=1$ 时 $\omega=z$，结论同样成立。证毕。

这一公式的含义是：压缩谱在外部复点 $z$ 处的预解式，可以借原谱在一个更深的上半平面点 $\omega(z)$ 处的预解式表示。它将局部生成函数关系转成每个上半平面点都能使用的解析方程。

## 111.2　为什么不能选错固定点

当原谱是有限原子测度时，(111.2) 可以通过通分化成一元代数方程，通常存在多个复根。为了不靠任意分支选择计算谱，需要证明上半平面中固定点恰好一个。

**定理 111.2（严格的上半平面唯一性）。** 对任意 $z\in\mathbb C^+$，方程
$$
\omega=z+\frac{1-t}{G_\mu(\omega)}
\tag{111.3}
$$
在 $\mathbb C^+$ 内恰有一个解。存在性由定理 111.1 保证。

**证明。** $t=1$ 时显然。设 $0<t<1$，反设 $\omega_1\ne\omega_2$ 是两个上半平面解。记 $G_i=G_\mu(\omega_i)$，$\eta_i=\operatorname{Im}\omega_i$，$\eta=\operatorname{Im}z>0$，并记
$$
A_i=\int|\omega_i-x|^{-2}d\mu(x).
$$
由积分式 $-\operatorname{Im}G_i=\eta_i A_i$。取 (111.3) 的虚部，
$$
\frac{(1-t)A_i}{|G_i|^2}=1-\frac{\eta}{\eta_i}<1.
\tag{111.4}
$$
另一方面，两个预解式的差为
$$
G_1-G_2=(\omega_2-\omega_1)\int\frac{d\mu(x)}{(\omega_1-x)(\omega_2-x)}.
$$
把两个固定点等式相减，代入上式并除以非零差 $\omega_1-\omega_2$，得到
$$
1=(1-t)\frac{\displaystyle\int[(\omega_1-x)(\omega_2-x)]^{-1}d\mu(x)}{G_1G_2}.
$$
然而右边绝对值由 Cauchy–Schwarz 不等式至多为
$$
\frac{(1-t)\sqrt{A_1A_2}}{|G_1G_2|}
=\sqrt{\left(1-\eta/\eta_1\right)\left(1-\eta/\eta_2\right)}<1,
$$
与等式矛盾。故至多有一个解，由已知存在性即得恰有一个。证毕。

可见即使清掉原子谱预解式的分母后得到多个复根，也只有满足原方程、并且位于上半平面的根能够描述压缩。这个唯一性证明并没有宣称简单的无阻尼固定点迭代会在任意初值下迅速收敛；它只保证真实从属点在该域的唯一性。

## 111.3　从原子处的极限确定原子秩

**定理 111.3（自由压缩的原子质量）。** 对任意 $a\in\mathbb R$，
$$
\nu(\{a\})=\frac{(\mu(\{a\})+t-1)_+}{t}.
\tag{111.5}
$$
因此压缩可以使某个原谱原子消失；如果原子的原始质量超过阈值 $1-t$，剩余的质量必须除以压缩维数比例才能得到新谱中的质量。

**证明。** 写 $p=\mu(\{a\})$、$q=\nu(\{a\})$。先证明若 $q>0$，则 $p=1-t+tq$。由柯西变换的积分表示及支配收敛，
$$
\lim_{\eta\downarrow0}\eta G_\nu(a+i\eta)=-iq.
$$
确实，$\eta/(a+i\eta-x)$ 的绝对值至多一，在 $x=a$ 处等于 $-i$，其余点趋零。因 $q>0$，取倒数可得 $(1/G_\nu(a+i\eta))/\eta\to i/q$。由 (111.1)，
$$
\frac{\omega(a+i\eta)-a}{\eta}\longrightarrow
i\left(1+\frac{1-t}{tq}\right).
$$
这表明 $\omega\to a$，且 $|\omega-a|/\operatorname{Im}\omega$ 保持有界，即沿非切向从上半平面接近。由于
$$
(\omega-a)G_\mu(\omega)=\int\frac{\omega-a}{\omega-x}\,d\mu(x),
$$
被积函数在 $x=a$ 处为一，在其他点趋零，绝对值统一受 $|\omega-a|/\operatorname{Im}\omega$ 控制。故在该路径由支配收敛知左边趋于 $p$。另一方面 (111.2) 给
$$
(\omega-a)G_\mu(\omega)=tG_\nu(a+i\eta)
\left(i\eta+\frac{1-t}{tG_\nu(a+i\eta)}\right)
=t i\eta G_\nu(a+i\eta)+1-t.
$$
取极限得到 $p=tq+1-t$，所以一旦 $q>0$，其大小必为公式所给。

还须证明在 $p>1-t$ 时 $q$ 不会为零。这里使用有限维几何的独立下界。由于定理 110.1 说明压缩谱只依赖 $\mu$，可以选取一个确定近似矩阵序列 $A_n$，全体特征值在共同紧区间内，经验谱趋于 $\mu$，且至少 $\lfloor pn\rfloor$ 个特征值恰等于 $a$。当 $p\in(0,1)$，可将 $\lfloor pn\rfloor$ 个坐标固定为 $a$，其余坐标以等权分位点近似条件测度 $(\mu-p\delta_a)/(1-p)$；当 $p=1$ 直接取 $A_n=aI$，当 $p=0$ 不要求这类固定坐标。令 $E_n=\ker(A_n-aI)$，$V_n$ 为维数 $r_n$ 的随机等距嵌入。有限维交集公式给
$$
\dim(E_n\cap\operatorname{im}V_n)\ \ge\ (\lfloor pn\rfloor+r_n-n)_+.
$$
对这交集的任意向量 $v=V_nu$，由 $A_n v=av$ 得 $V_n^*A_nV_nu=au$。故压缩矩阵恰位于 $a$ 的根数至少为该维数。除以 $r_n$ 取极限下界，并对闭集 $\{a\}$ 应用弱收敛的 Portmanteau 不等式，遂得
$$
q\ \ge\ \limsup_n\nu_{V_n^*A_nV_n}(\{a\})\
\ge\ \frac{(p+t-1)_+}{t}.
$$
因此 $p>1-t$ 必有 $q>0$，由前半证得等式。若 $p\le1-t$，前半证说明 $q>0$ 会强制 $p>1-t$，所以只能 $q=0$。两种情况合并即得 (111.5)。证毕。

几何计数给出了强制存留的精确根数量的下界，但它本身不能排除许多接近 $a$ 的非精确根在弱极限中聚成额外原子。从属式和非切向边界分析恰好补足了这个反向限制。

## 111.4　两个模型核对与计算例子

若 $\mu=(1-\alpha)\delta_0+\alpha\delta_1$，则 (111.5) 给压缩零原子 $(t-\alpha)_+/t$ 与一原子 $(\alpha+t-1)_+/t$，和第一百零八章的压缩 Jacobi 公式一致。若 $\mu$ 是无原子的连续谱，所有位置的 $p$ 均为零，因此压缩谱不能出现原子；但这仅排除点质量，并不直接证明它一定有处处光滑的密度。

例如取 $\mu=\frac14\delta_0+\frac34\delta_2$、$t=1/2$。零点质量 $1/4$ 未超过阈值 $1-t=1/2$，完全消失；点二的原子压缩后质量为 $(3/4+1/2-1)/(1/2)=1/2$。剩余一半为非原子部分。若需完整谱，则用
$$
G_\mu(\omega)=\frac1{4\omega}+\frac3{4(\omega-2)}
=\frac{\omega-1/2}{\omega(\omega-2)}
$$
代入 (111.3)，得到
$$
\omega=z+\frac12\frac{\omega(\omega-2)}{\omega-1/2}.
$$
对上半平面 $z$，该式可化成二次方程 $\omega^2+(1-2z)\omega+z=0$，选择唯一位于上半平面的解，然后用 $G_\nu(z)=2G_\mu(\omega)$ 即可计算所需谱变换。这里原子的存留不必先求解二次方程：只需原始原子质量与压缩比例。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十一章)

<div data-mb-exercise="ch111-ex01">

**习题 111.1。** 若 $\mu=\delta_a$，直接求 (111.3) 的唯一从属点，恢复 $G_\nu(z)$，并核对原子公式。

</div>

<div data-mb-exercise="ch111-ex02">

**习题 111.2。** 假定 $t\in(0,1)$。给定一个上半平面解 $\omega$，证明 $|G_\mu(\omega)|^{-2}\int |\omega-x|^{-2}d\mu(x)\ge1$，再结合 (111.4) 推出 $\operatorname{Im}\omega\ge\operatorname{Im}z/t$。

</div>

<div data-mb-exercise="ch111-ex03">

**习题 111.3。** 设 $\mu=\frac12\delta_{-2}+\frac3{10}\delta_0+\frac15\delta_3$。分别取 $t=4/5,t=1/2$，求压缩谱在这三个点的原子质量，并说明是否可能在其他点产生新原子。

</div>

<div data-mb-exercise="ch111-ex04">

**习题 111.4。** 若原谱有质量 $p$ 的某个原子，先以比例 $t$ 压缩再以比例 $s$ 压缩。直接用原子公式两次计算最终原子质量，并与一次以 $st$ 压缩核对。

</div>

<div data-mb-exercise="ch111-ex05">

**习题 111.5。** 对正文中的两点谱例子，取 $z=i$。解其从属二次方程，明确哪个根位于上半平面，并由固定点方程求对应的 $G_\nu(i)$ 表达式。

</div>

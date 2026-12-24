# 第二十四章　正的权重曲率怎样变成一个可控制的非齐次解

前面用 Cauchy–Green 积分在局部解过 $\bar\partial u=f$；但若要在整个复空间中求解，还得回答一个额外问题：解在无穷远处能不能用某个平方积分控制？这里不是先写解核，而是改变测量解的方式。带权积分使伴随算子出现一个新项，和原算子交换时，它会恰好露出权函数的复二阶导数。只要这部分正，就能把一个作用在测试函数上的估计变成实际解的范数上界。

## 24.1 带权空间里的伴随不是简单的负导数

设 $\phi\in C^2(\mathbb C^n,\mathbb R)$。记内积与范数为
$$
 \langle u,v\rangle_\phi=\int_{\mathbb C^n}u\,\overline v\,e^{-\phi}dV,
 \qquad \|u\|_\phi^2=\langle u,u\rangle_\phi,
$$
其中 $dV$ 是实 $2n$ 维 Lebesgue 测度，内积对第一变量线性。对 $(0,q)$ 形式，取递增指标对应的楔积基为标准正交基，再对各系数加总。写 $D_j=\partial_{\bar z_j}$、$\phi_{j\bar k}=\partial_{\bar z_k}\partial_{z_j}\phi$。紧支撑测试上的形式伴随为
$$
             D_j^*=-\partial_{z_j}+\partial_{z_j}\phi,
        \qquad [D_k,D_j^*]v=\phi_{j\bar k}v .
 \tag{24.1}
$$
第一式由分部积分把导数移过权函数得到，第二式中常系数导数的交换项抵消，只留下乘子 $\partial_{\bar z_k}\partial_{z_j}\phi$。

在 $(0,1)$ 形式空间写 $v=\sum_j v_j\,d\bar z_j$。令 $T$ 为从函数到 $(0,1)$ 形式的最大弱 $\bar\partial$，令 $S$ 为从 $(0,1)$ 到 $(0,2)$ 形式的最大弱 $\bar\partial$；最大弱定义域是指对象包含在相应加权空间，且分布导数也包含在目标加权空间。两者都稠密定义且闭：加权平方收敛在每个紧区上蕴含普通平方收敛，可以在分布意义取极限。由于混合导数交换，$T(D(T))\subset\ker S$。

## 24.2 平方相加后，混合导数项恰好抵消

**命题 24.1（全空间加权基本恒等式）。** 对紧支撑光滑 $(0,1)$ 形式 $v$，
$$
 \|T^*v\|_\phi^2+\|Sv\|_\phi^2
  =\sum_{j,k}\|D_kv_j\|_\phi^2+
            \int_{\mathbb C^n}\sum_{j,k}\phi_{j\bar k}v_j\overline{v_k}\,e^{-\phi}dV.
 \tag{24.2}
$$
这里 $T^*$ 是加权 Hilbert 伴随；在这些形式上，$T^*v=\sum_j D_j^*v_j$。

**证明。** 对 $T$ 的弱定义直接分部积分，给所称的伴随公式。其范数平方展开为
$$
 \sum_{j,k}\langle D_j^*v_j,D_k^*v_k\rangle_\phi
 =\sum_{j,k}\langle D_kv_j,D_jv_k\rangle_\phi
       +\int \sum_{j,k}\phi_{j\bar k}v_j\overline{v_k}\,e^{-\phi}dV,
$$
这里先把第二个因子上的伴随移到第一个因子，再用 (24.1) 交换次序，最后把剩下的伴随移回。另一方面，
$$
 \|Sv\|_\phi^2=\sum_{j<k}\|D_jv_k-D_kv_j\|_\phi^2
     =\sum_{j,k}\|D_kv_j\|_\phi^2-\sum_{j,k}\langle D_kv_j,D_jv_k\rangle_\phi .
$$
交叉和交换 $j,k$ 就取共轭，所以本来就是实数。两式相加得到 (24.2)。$\square$

用 $A_\phi(z)$ 表示满足 $\langle A_\phi v,v\rangle_{\mathbb C^n}=\sum_{j,k}\phi_{j\bar k}v_j\bar v_k$ 的 Hermitian 算子；这里 $\langle \cdot,\cdot\rangle_{\mathbb C^n}$ 同样对第一变量线性。下文只要求 $A_\phi$ 正定，不预先要求其最小特征值有全空间统一正下界。

**命题 24.2（到弱定义域的估计）。** 若 $A_\phi\ge0$，则对 $v\in D(T^*)\cap D(S)$，
$$
          \int \langle A_\phi v,v\rangle_{\mathbb C^n} e^{-\phi}dV
             \le \|T^*v\|_\phi^2+\|Sv\|_\phi^2 .
 \tag{24.3}
$$

**证明。** 紧支撑光滑函数在 $D(T)$ 的图范数中稠密：先以 $\chi(z/R)$ 截断，再在固定紧支撑附近卷积正则。截断带来的导数乘子为 $O(1/R)$；卷积时 $T$ 的常系数导数与卷积交换，权重在固定紧集上同普通 Lebesgue 权重等价。因而 $D(T^*)$ 可由形式伴随公式的分布表达式是否属于加权空间来判定：若属于，将测试恒等式由上述稠密性延拓即可；若已在伴随定义域，紧支撑测试又读出同一分布。

现在对 $v\in D(T^*)\cap D(S)$ 做同样的两步。截断时 $S(\chi_Rv)-\chi_R Sv=\bar\partial\chi_R\wedge v$，而 $T^*(\chi_R v)-\chi_R T^*v=-\sum_j(\partial_{z_j}\chi_R)v_j$，故误差在加权范数中都趋零。对紧支撑形式卷积时，唯一需要控制的不交换项来自 $T^*$ 的乘子 $b_j=\partial_{z_j}\phi$。它是
$$
 b_j(v_j*\rho_\delta)-(b_j v_j)*\rho_\delta
  =\int \bigl(b_j(z)-b_j(z-\xi)\bigr)
                         v_j(z-\xi)\rho_\delta(\xi)\,dV(\xi).
$$
$b_j$ 在相关紧集上一致连续；用其连续模量和卷积的 $L^2$ 范数界，知此误差趋零。于是可用紧支撑光滑形式在两个算子的共同图范数中逼近。对 (24.2) 丢掉非负导数和，在逼近列中选取几乎处处收敛的子列；对非负曲率项用 Fatou，给出 (24.3)。$\square$

## 24.3 用闭形式的正交投影把估计传给实际解

**定理 24.3（全空间 Hörmander 型解估计）。** 假设 $A_\phi$ 处处正定，$f$ 是加权平方可积的 $(0,1)$ 形式，且 $Sf=0$。若
$$
               M^2=\int \langle A_\phi^{-1} f,f\rangle_{\mathbb C^n}
                               e^{-\phi}dV<\infty,
$$
则存在 $u$ 满足 $Tu=f$，且
$$
                    \|u\|_\phi^2\le M^2 .
 \tag{24.4}
$$
当 $A_\phi\ge cI$、$c>0$ 时，自动有 $M^2\le c^{-1}\|f\|_\phi^2$。在众多解中存在唯一最小范数解，由对 $\ker T$ 取正交补确定。

**证明。** 对 $v\in D(T^*)$，写 $v=v_0+v_1$，其中 $v_0$ 是 $v$ 在闭子空间 $\ker S$ 上的正交投影。因为 $T(D(T))\subset\ker S$，有 $\langle Tw,v_1\rangle_\phi=0$ 对一切 $w\in D(T)$ 成立。因此 $v_1\in D(T^*)$ 且 $T^*v_1=0$，并且 $v_0\in D(T^*)\cap D(S)$、$Sv_0=0$。点态使用 $A_\phi^{1/2}$ 与 $A_\phi^{-1/2}$ 配对，由 (24.3) 得
$$
 |\langle v,f\rangle_\phi|=|\langle v_0,f\rangle_\phi|
   \le M\left(\int\langle A_\phi v_0,v_0\rangle e^{-\phi}dV\right)^{1/2}
   \le M\|T^*v\|_\phi .
$$
于是 $T^*v\mapsto\langle v,f\rangle_\phi$ 定义了一个良定义、范数至多 $M$ 的线性泛函。延拓到整个函数 Hilbert 空间并用 Riesz 表示，得到 $\|u\|_\phi\le M$，且 $\langle T^*v,u\rangle_\phi=\langle v,f\rangle_\phi$。将 $v$ 取为紧支撑光滑测试形式并取共轭，这正是 $Tu=f$ 的分布恒等式。最后两解之差在闭子空间 $\ker T$ 内，用正交分解给最小范数解及唯一性。$\square$

检验 $Sf=0$ 不是附带要求，而是 $ST=0$ 所迫。这里在全空间证明了估计，没有边界积分；对一般有界域不能原样略去边界项。历史来源见 [Hörmander 的原始论文](https://doi.org/10.1007/BF02391775)。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1** 在一维严格按 $\partial_z=(\partial_x-i\partial_y)/2$ 的约定，为紧支撑函数推导 (24.1) 的伴随公式。在 $\phi=\alpha|z|^2$ 时算出交换子。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2** 在 $\mathbb C^2$ 取 $\phi=|z|^2$、$f=\bar z_2\,d\bar z_1$，证明它虽加权平方可积却没有弱解 $Tu=f$。再求 $f=z_2\,d\bar z_1$ 的一个平方可积解。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3** 在一维令 $\phi(z)=a|z|^2+b|z|^4$，$a,b>0$。求 $A_\phi$，并写出 (24.4) 对 $f=g\,d\bar z$ 给出的精确权重上界。与只使用曲率下界 $a$ 的上界比较。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4** 令 $\phi(z)=\sum_j \alpha_j|z_j|^2$，$\alpha_j>0$。证明定理中的右端可以写成 $\sum_j\alpha_j^{-1}\|f_j\|_\phi^2$。对 $f=d\bar z_\ell$ 算出一个解的精确平方范数，并验证它命中这一上界。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5** 若 $h$ 为整函数，证明 $\phi$ 改成 $\phi+2\Re h$ 后的 Levi 算子不变，且乘 $e^{-h}$ 把新权空间酉等距地送到旧权空间，并与 $\bar\partial$ 交换。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)

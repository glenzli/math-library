# 第三章　用三个序列项估计误差比率

三个实数 $4,11/4,37/16$ 来自一个趋于 $2$ 的序列。两个相邻差是 $-5/4$ 和 $-7/16$，差的比值为 $7/20$。如果误差真的每一步乘 $7/20$，这三项便确定了一个极限估计 $27/13$。实际的误差含有两个不同的等比项，估计还差 $1/13$。这次改进来自用样本推定缩放比，推定本身也会消耗精度。

## 3.1 从相邻差到极限估计

设 $(s_n)_{n\geq0}$ 是实序列，记
$$
d_n=s_{n+1}-s_n,\qquad c_n=s_{n+2}-2s_{n+1}+s_n=d_{n+1}-d_n.
$$
在单一等比误差模型 $s_n=L+a\lambda^n$ 下，相邻差的比值是 $\lambda$，只要 $d_n\neq0$。从两项消去这一误差时，通常使用 $(s_{n+1}-\lambda s_n)/(1-\lambda)$。把 $\lambda$ 换成 $d_{n+1}/d_n$ 并化简，就得到下式。

**定义 3.1（Aitken 二阶差分变换）。** 对 $c_n\neq0$ 的每个 $n$，定义
$$
A_n=s_n-\frac{d_n^2}{c_n}.
$$
若 $c_n=0$，该三元组上的变换未定义。实际计算可在这种情况下保留原样本。若 $d_n=0$ 而 $c_n\neq0$，代入定义得到 $A_n=s_n$，虽然此时相邻差的比率未定义。

**命题 3.2（单模态精确性）。** 若 $s_n=L+a\lambda^n$，其中 $a\neq0$ 和 $0<|\lambda|<1$，则每个 $A_n$ 都有定义且等于 $L$。

**证明。** 有 $d_n=a(\lambda-1)\lambda^n$ 和 $c_n=a(\lambda-1)^2\lambda^n$，故 $c_n\neq0$，并且 $d_n^2/c_n=a\lambda^n$。变换正好消去这个量。若 $a=0$，三元组恒定，所有二阶差分均为零。若取 $\lambda=0$ 并约定 $\lambda^0=1$，则 $s_0=L+a$ 而后续项全等于 $L$。当 $a\neq0$ 时，第一组三元组仍给出 $L$，其后的变换均未定义。

几何步长产生的 $h_n^p$ 等于 $h_0^p(r^{-p})^n$。已知 $p$ 时可以直接使用第一章的固定比率 $r^{-p}$。二阶差分变换用第三个样本估计这个比率，因此原始序列也可以来自没有步长参数的迭代。

## 3.2 比率稳定时的加速

**定理 3.3（渐近误差比率判据）。** 设实序列 $s_n\to L$，记 $e_n=s_n-L$。若 $e_n$ 最终非零且
$$
\frac{e_{n+1}}{e_n}\longrightarrow\lambda,\qquad |\lambda|<1,
$$
则 $A_n$ 最终有定义，且 $(A_n-L)/e_n\to0$。

**证明。** 设 $r_n=e_{n+1}/e_n$，对足够大的 $n$，两个连续比值都有定义。从二阶差分直接得到
$$
\frac{c_n}{e_n}=1-2r_n+r_nr_{n+1}\longrightarrow(1-\lambda)^2>0.
$$
因此 $c_n$ 最终非零。再将 $A_n-L$ 通分，化去 $e_n$ 得
$$
\frac{A_n-L}{e_n}
=\frac{r_n r_{n+1}-r_n^2}{1-2r_n+r_nr_{n+1}}
\longrightarrow0 .
$$
这个结论比较的是变换后的误差与同一指标处的原误差。定义在第 $n$ 项使用了直到第 $n+2$ 项的数据，比较计算成本时要计入这些输入。

两种等比误差叠加时还能写出精确的剩余误差。设 $e_n=a\lambda^n+b\mu^n$，其中 $a,b\neq0$、$0<|\mu|<|\lambda|<1$。直接通分得
$$
A_n-L
=\frac{e_ne_{n+2}-e_{n+1}^2}{c_n}
=\frac{ab(\lambda-\mu)^2(\lambda\mu)^n}
{a(1-\lambda)^2\lambda^n+b(1-\mu)^2\mu^n}.
$$
分子中的 $a^2$ 与 $b^2$ 项分别消去。分母除以 $a\lambda^n$ 后趋于 $(1-\lambda)^2$，所以其在大 $n$ 时非零，并且
$$
\frac{A_n-L}{\mu^n}\longrightarrow
b\,\frac{(\lambda-\mu)^2}{(1-\lambda)^2}.
$$
变换后的误差由衰减较快的 $\mu^n$ 控制。

章首用的是 $s_n=2+2^{-n}+4^{-n}$。前三项给 $d_0=-5/4$、$c_0=13/16$，故 $A_0=4-(25/16)/(13/16)=27/13$。后移一个位置，第二个分母为 $17/64$，混合模态公式给 $A_1-2=1/34$。两个误差已经比原来的 $2$ 和 $3/4$ 小，公式还说明了此后的衰减比例。

### 正常收敛的输入也会产生异常组合

序列 $s_n=L+1/(n+1)$ 的误差比值趋于一。记 $k=n+1$，则 $d_n=-1/[k(k+1)]$ 和 $c_n=2/[k(k+1)(k+2)]$，从而 $A_n-L=1/[2(k+1)]$。误差比原来小一个趋于 $1/2$ 的因子，阶仍为 $1/k$。

还可以使组合结果沿子列发散。对每个 $m\geq0$，取 $u_m=1/(m+2)$ 并按三项一组定义
$$
s_{3m}=u_m,\qquad s_{3m+1}=u_m+u_m^2,\qquad
s_{3m+2}=u_m+2u_m^2+u_m^5.
$$
整条输入序列趋于零。对每一组的第一项，$d_{3m}=u_m^2$、$c_{3m}=u_m^5>0$，故 $A_{3m}=u_m-1/u_m\to-\infty$。二阶差分虽然处处可在这些窗口上作为分母，它相对于一阶差分平方的大小仍可能不足以给出稳定的组合。

## 3.3 用误差预算检查分母

设三元组的精确值是 $s_n,s_{n+1},s_{n+2}$，观测值为 $\widehat s_n,\widehat s_{n+1},\widehat s_{n+2}$。各观测误差的绝对值至多为 $\varepsilon\geq0$，用观测值按精确算术计算 $\widehat d,\widehat c$ 与 $\widehat A$。由一阶、二阶差分的系数绝对值之和，分别有
$$
|\widehat d-d_n|\leq2\varepsilon,\qquad
|\widehat c-c_n|\leq4\varepsilon .
$$

**命题 3.4（已知输入精度时的可核对门槛）。** 若 $|\widehat c|>4\varepsilon$，则真正的变换 $A_n$ 有定义，且
$$
|\widehat A-A_n|
\leq \varepsilon
+\frac{4\varepsilon(|\widehat d|+\varepsilon)}{|\widehat c|}
+\frac{4\varepsilon(|\widehat d|+2\varepsilon)^2}
       {|\widehat c|(|\widehat c|-4\varepsilon)}. \tag{3.1}
$$

**证明。** 三角不等式给 $|c_n|\geq|\widehat c|-4\varepsilon>0$。展开分式差
$$
\frac{\widehat d^{\,2}}{\widehat c}-\frac{d_n^2}{c_n}
=\frac{(\widehat d-d_n)(\widehat d+d_n)}{\widehat c}
 +d_n^2\frac{c_n-\widehat c}{\widehat c\,c_n}.
$$
使用 $|d_n|\leq|\widehat d|+2\varepsilon$ 和上述两个差分界，第一项绝对值至多为 $4\varepsilon(|\widehat d|+\varepsilon)/|\widehat c|$。第二项由 $c_n$ 的下界控制，得到 (3.1) 的最后一项。加上 $|\widehat s_n-s_n|\leq\varepsilon$ 即得结论。

取观测三元组 $1,1/2,1/4$。若 $\varepsilon=10^{-2}$，观测到的二阶差分为 $1/4$，大于 $4\varepsilon=1/25$，因而真正分母必非零。观测变换值是零。当精确序列偏离单一等比模型时，(3.1) 只控制观测变换相对于精确数据变换的偏差。关于极限的误差还须由序列模型另外控制。若把观测值全缩小一百倍，继续用原来的绝对误差预算，则观测分母变成 $1/400$。这时零三元组也符合观测区间，真正分母可能为零。保留未变换样本可以避免这一次未认证的除法。

## 习题

<div data-mb-exercise="ch03-ex01">

**3.1　交替误差。** 对 $s_n=3+2(-1/2)^n$，列出前三项，算出相邻差的比值及第一项的 Aitken 变换。说明负的误差比率在哪一步起作用。

</div>

<div data-mb-exercise="ch03-ex02">

**3.2　外推值与最新样本。** 对 $s_n=2\cdot3^{-n}-9^{-n}$，求第一项变换，分别与窗口首项、末项的误差比较。证明所有变换均有定义，且变换后的误差相对于同指标的原误差趋零。

</div>

<div data-mb-exercise="ch03-ex03">

**3.3　代数衰减的剩余常数。** 设 $s_n=L+1/(n+1)^2$。求误差比率的极限，并证明
$$
\frac{A_n-L}{s_n-L}\longrightarrow\frac13 .
$$
可先令 $k=n+1$，分别计算 $k^3d_n$ 和 $k^4c_n$ 的极限。

</div>

<div data-mb-exercise="ch03-ex04">

**3.4　观测三元组与可验证分母。** 对观测 $1,1/2,1/4$ 和误差界 $\varepsilon=1/100$，计算 $\widehat A$ 及 (3.1) 的数值上界。把三元组整体缩小一百倍，误差界不变，给出一个落在观测区间内且真正变换未定义的三元组。

</div>

<div data-mb-exercise="ch03-ex05">

**3.5　改变尺度与出现零分母。** 若将原序列变为 $t_n=\alpha s_n+\beta$，其中 $\alpha\neq0$，证明每个窗口新的变换有定义当且仅当原来的有定义，并写出结果之间的关系。再构造一个严格为正且趋于零的序列，使得无限多个窗口的一阶差不为零而二阶差为零。

</div>

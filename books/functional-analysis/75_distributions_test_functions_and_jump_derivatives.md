# 第七十五章　分布与测试函数：阶跃的导数为什么还有一点质量

经典导数不能直接描述函数在跳点处的变化。分布导数通过对测试函数求导定义，因此可统一处理局部可积函数的经典导数及跳跃项。本章定义分布与其导数，讨论典型例子，并证明分段光滑函数的分布导数公式。

## 75.1 什么叫一个分布

在实线上，测试函数空间记为 $\mathcal D(\mathbb R)=C_c^\infty(\mathbb R)$，即光滑且有紧支撑的函数。本章用线性交配 $T(\varphi)$，不在测试函数上加复共轭。一个**分布** $T$ 是该空间上的线性泛函，并满足：对每个固定紧集 $K$，存在整数 $m\ge0$ 与常数 $C$，使所有支撑在 $K$ 内的测试函数都满足
$$
                    |T(\varphi)|\le C\max_{0\le j\le m}
                                     \sup_{x\in K}|\varphi^{(j)}(x)|.
 \tag{75.1}
$$
这里的有限阶 $m$ 可以随 $K$ 改变，这与 [第七十三章](73_frechet_spaces_and_uniform_boundedness_by_seminorms.md) 中光滑函数空间上的连续线性泛函可由有限个半范数控制的性质相似。不同之处在于，此处先固定测试函数的支撑范围，而不要求对任意紧集均适用同一个微分阶数。

局部可积函数 $f$ 给出分布 $T_f(\varphi)=\int f(x)\varphi(x)\,dx$；式（75.1）只用 $m=0$ 即可。局部有限测度也类似。特别地，点质量
$$
                    \delta_a(\varphi)=\varphi(a)
$$
也是分布。这不是一个平常可积函数在一点取了无穷大，而是一个对测试函数作取值的线性算子。若用非负光滑单位质量核 $\rho_\varepsilon(x-a)=\varepsilon^{-1}\rho((x-a)/\varepsilon)$ 模拟它，积分取样趋于 $\varphi(a)$，严格表达了这种集中。

## 75.2 把导数交给测试函数

定义分布导数和光滑乘子为
$$
        (DT)(\varphi)=-T(\varphi'),\qquad
        (gT)(\varphi)=T(g\varphi)\quad(g\in C^\infty(\mathbb R)).
 \tag{75.2}
$$
分布导数使式（75.1）中的控制阶数至多增加一阶；由乘积法则及 $g$ 的各阶导数在紧集上的有界性，光滑函数与分布的乘积仍具有有限阶控制。若 $f$ 经典可微且导数局部可积，并且在紧区间上满足分部积分公式（例如 $f\in C^1$，或 $f$ 局部绝对连续），则 $D T_f=T_{f'}$。光滑函数 $g$ 与分布的乘积有明确定义，但不能由此定义任意两个分布的乘积。

例如
$$
       \delta_a^{(k)}(\varphi)=(-1)^k\varphi^{(k)}(a),
       \qquad
       g\delta_a'=g(a)\delta_a'-g'(a)\delta_a .
 \tag{75.3}
$$
后一式由展开 $(g\varphi)'(a)$ 得到；尤其需注意第二项的负号。该公式表明高阶点支撑分布依赖测试函数在相应点的导数值，而不限于函数值。

## 75.3 分段光滑函数：把每个跳跃送到它所在的点

**定理 75.1（分布导数的跳跃公式）。** 设 $f$ 在有限多个分割点 $a_j$ 之外分段 $C^1$，并且在各分割点的两侧分别具有 $C^1$ 延拓。记 $f'_{\rm pw}$ 为分段经典导数，则
$$
              D T_f=T_{f'_{\rm pw}}
                  +\sum_j \bigl(f(a_j+)-f(a_j-)\bigr)\delta_{a_j}.
 \tag{75.4}
$$

**证明。** 将 $-\int f\varphi'$ 分别在各区间上进行分部积分。各区间内部的积分项合并为 $\int f'_{\rm pw}\varphi$。在一个分割点 $a_j$，左侧区间的端点项是 $-f(a_j-)\varphi(a_j)$，右侧区间的端点项为 $+f(a_j+)\varphi(a_j)$；两者之和为跳跃量乘以 $\varphi(a_j)$。无穷远处的边界项为零，因为 $\varphi$ 紧支撑。该等式对任意测试函数成立，故得式（75.4）。

例如，指示函数 $\mathbf1_{(0,\infty)}$ 的经典导数在跳点之外为零，但它的分布导数是 $\delta_0$。而 $|x|$ 虽在零点不可微，但在该点连续，故一阶分布导数没有点质量；二阶分布导数则含点质量项。

## 习题

<div data-mb-exercise="ch75-ex01">

**75.1** 令 $H=\mathbf1_{(0,\infty)}$。不用跳跃公式，直接从式（75.2）计算 $(D T_H)(\varphi)$。讨论改变 $H(0)$ 为任意实数是否影响结果。

</div>

<div data-mb-exercise="ch75-ex02">

**75.2** 对 $f(x)=|x|$，依次计算 $D T_f$ 和 $D^2 T_f$。分别说明是否含有点质量项及其原因。

</div>

<div data-mb-exercise="ch75-ex03">

**75.3** 令 $f=\mathbf1_{(0,1)}$。求 $D T_f$ 和 $D^2 T_f$。对任意 $\varphi$，写出后一分布的取值并核对两个端点的符号。

</div>

<div data-mb-exercise="ch75-ex04">

**75.4** 对任意光滑 $g$，直接验证式（75.3）关于 $g\delta_a'$ 的公式。代入 $g(x)=x,a=0$，为什么 $x\delta_0'$ 并不为零？

</div>

<div data-mb-exercise="ch75-ex05">

**75.5** 设 $\rho\ge0$、$\rho\in C_c^\infty(\mathbb R)$，$\int\rho=1$。求 $\int\rho_\varepsilon(x-a)\varphi(x)dx-\varphi(a)$ 的一个 $O(\varepsilon)$ 的具体上界。若 $\rho$ 偶且测试函数有界二阶导数，能否将该上界改进为 $O(\varepsilon^2)$？

</div>

[本章习题解答](SOLUTIONS.md#第七十五章)

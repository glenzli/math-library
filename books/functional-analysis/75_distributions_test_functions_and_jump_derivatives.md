# 第七十五章　分布与测试函数：阶跃的导数为什么还有一点质量

阶跃函数在跳点之外的导数都是零，但如果把整次变化当成零，微积分基本关系就丢掉了跳跃本身。分布导数不要求原函数在每点有斜率，而是用测试函数把变化读出来：先把导数交给光滑的测试函数，再用线性泛函记下结果。本章先说明读数应满足怎样的有限阶控制，再将普通导数、点质量和跃迁统一到一个积分公式里。

## 75.1 什么叫一个分布

在实线上，测试函数空间记为 $\mathcal D(\mathbb R)=C_c^\infty(\mathbb R)$，即光滑且有紧支撑的函数。本章用线性交配 $T(\varphi)$，不在测试函数上加复共轭。一个**分布** $T$ 是该空间上的线性泛函，并满足：对每个固定紧集 $K$，存在整数 $m\ge0$ 与常数 $C$，使所有支撑在 $K$ 内的测试函数都满足
$$
                    |T(\varphi)|\le C\max_{0\le j\le m}
                                     \sup_{x\in K}|\varphi^{(j)}(x)|.
 \tag{75.1}
$$
这里的有限阶 $m$ 可以随 $K$ 改变，正像 [第七十三章](73_frechet_spaces_and_uniform_boundedness_by_seminorms.md) 的光滑函数空间中，每种连续读数只需有限个半范数控制。不同在于我们先固定测试支撑，不要求一个全局的阶数适用于任意远的紧集。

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
第一个定义使式（75.1）所需阶数最多增加一；第二个由乘积法则及紧集上各阶 $g$ 的有界性仍满足有限阶控制。若 $f$ 经典可微且导数局部可积，并且可在紧区间应用积分分部（例如 $f\in C^1$，或 $f$ 局部绝对连续），则 $D T_f=T_{f'}$。光滑 $g$ 与分布相乘有定义，不代表普通分布之间也能任意相乘。

例如
$$
       \delta_a^{(k)}(\varphi)=(-1)^k\varphi^{(k)}(a),
       \qquad
       g\delta_a'=g(a)\delta_a'-g'(a)\delta_a .
 \tag{75.3}
$$
后一式将 $(g\varphi)'(a)$ 展开即可；第二项的负号不能省。这个计算说明点质量的高阶导数读的不只是函数在点上的值，还包括点附近的变化。

## 75.3 分段光滑函数：把每个跳跃送到它所在的点

**定理 75.1（分布导数的跳跃公式）。** 设 $f$ 在若干有限分割点 $a_j$ 之外分段 $C^1$，并且在每个分割点的两侧有相应的 $C^1$ 延拓。记 $f'_{\rm pw}$ 为分段经典导数，则
$$
              D T_f=T_{f'_{\rm pw}}
                  +\sum_j \bigl(f(a_j+)-f(a_j-)\bigr)\delta_{a_j}.
 \tag{75.4}
$$

**证明。** 将 $-\int f\varphi'$ 分到各分段上积分分部。分段内部给 $\int f'_{\rm pw}\varphi$。在一个分割点 $a_j$，左段的端项是 $-f(a_j-)\varphi(a_j)$，右段则是 $+f(a_j+)\varphi(a_j)$；它们的合并正好是跳跃量乘 $\varphi(a_j)$。无穷远没有贡献，因为 $\varphi$ 紧支撑。对每个测试函数成立，便得式（75.4）。

例如，指示函数 $\mathbf1_{(0,\infty)}$ 的经典导数在跳点之外为零，但它的分布导数是 $\delta_0$。而 $|x|$ 虽然在零点无经典导数，它自身没有跳，故一阶分布导数没有点质量；点质量在再求一次导数时才出现。

## 习题

<div data-mb-exercise="ch75-ex01">

**75.1** 令 $H=\mathbf1_{(0,\infty)}$。不用跳跃公式，直接从式（75.2）计算 $(D T_H)(\varphi)$。若把 $H(0)$ 另填成任意实数，结果会变吗？

</div>

<div data-mb-exercise="ch75-ex02">

**75.2** 对 $f(x)=|x|$，依次计算 $D T_f$ 和 $D^2 T_f$。为什么第一步无点质量，而第二步有？

</div>

<div data-mb-exercise="ch75-ex03">

**75.3** 令 $f=\mathbf1_{(0,1)}$。求 $D T_f$ 和 $D^2 T_f$。对任意 $\varphi$，写出后一分布的读数并核对两个端点的符号。

</div>

<div data-mb-exercise="ch75-ex04">

**75.4** 对任意光滑 $g$，直接验证式（75.3）关于 $g\delta_a'$ 的公式。代入 $g(x)=x,a=0$，为什么 $x\delta_0'$ 并不为零？

</div>

<div data-mb-exercise="ch75-ex05">

**75.5** 设 $\rho\ge0$、$\rho\in C_c^\infty(\mathbb R)$，$\int\rho=1$。给 $\int\rho_\varepsilon(x-a)\varphi(x)dx-\varphi(a)$ 写出一个 $O(\varepsilon)$ 的具体界。若 $\rho$ 偶且测试函数有界二阶导数，可否改成 $O(\varepsilon^2)$？

</div>

[本章习题解答](SOLUTIONS.md#第七十五章)

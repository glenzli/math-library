# 第七十五章　分布与测试函数：阶跃的导数为什么还有一点质量

经典导数不能直接描述函数在跳点处的变化。分布导数通过对测试函数求导定义，因此可统一处理局部可积函数的经典导数及跳跃项。本章定义分布与其导数，讨论典型例子，并证明分段光滑函数的分布导数公式。

## 75.1 什么叫一个分布

在实线上，测试函数空间记为 $\mathcal D(\mathbb R)=C_c^\infty(\mathbb R)$，即光滑且有紧支撑的函数。本章用线性配对 $T(\varphi)$，不在测试函数上加复共轭。一个**分布** $T$ 是该空间上的线性泛函，并满足：对每个固定紧集 $K$，存在整数 $m\ge0$ 与常数 $C$，使所有支撑在 $K$ 内的测试函数都满足
$$
                    |T(\varphi)|\le C\max_{0\le j\le m}
                                     \sup_{x\in K}|\varphi^{(j)}(x)|.
 \tag{75.1}
$$
这里的有限阶 $m$ 与常数 $C$ 可以依赖于紧集 $K$，但在固定 $K$ 上对所有相应测试函数统一。这与 [第七十三章](73_frechet_spaces_and_uniform_boundedness_by_seminorms.md) 的半范数连续性判据相符：固定支撑空间 $\mathcal D_K=\{\varphi\in C_c^\infty(\mathbb R):\operatorname{supp}\varphi\subset K\}$ 上，式（75.1）恰表示限制泛函在各阶导数上确界半范数诱导的拓扑下连续。通常分布不要求存在适用于所有紧集的统一控制阶数。

局部可积函数 $f$ 给出分布 $T_f(\varphi)=\int f(x)\varphi(x)\,dx$；式（75.1）只用 $m=0$ 即可。局部有限的非负测度（或总变差局部有限的复测度）也类似。特别地，点质量
$$
                    \delta_a(\varphi)=\varphi(a)
$$
也是分布。这不是一个平常可积函数在一点取了无穷大，而是一个对测试函数作取值的线性算子。若用非负、紧支撑、光滑的单位质量核 $\rho$（$\int\rho=1$）所定义的 $\rho_\varepsilon(x-a)=\varepsilon^{-1}\rho((x-a)/\varepsilon)$（$\varepsilon>0$）模拟它，积分取样趋于 $\varphi(a)$，严格表达了这种集中。

## 75.2 把导数交给测试函数

定义分布导数和光滑乘子为
$$
        (DT)(\varphi)=-T(\varphi'),\qquad
        (gT)(\varphi)=T(g\varphi)\quad(g\in C^\infty(\mathbb R)).
 \tag{75.2}
$$
分布导数与光滑函数乘法均定义分布。具体地，若 $T$ 在紧集 $K$ 上满足式（75.1），则 $\varphi'$ 的支撑仍包含于 $K$，所以 $DT$ 具有同类型的至多 $m+1$ 阶控制；由 Leibniz 公式及 $g$ 的各阶导数在 $K$ 上有界，$gT$ 仍具有至多 $m$ 阶控制。若 $f$ 局部绝对连续（特别地，若 $f\in C^1$），则其几乎处处导数 $f'$ 局部可积，且对每个紧支撑测试函数可作分部积分，得到 $D T_f=T_{f'}$。单有导数几乎处处存在及局部可积不足以推出该等式，例如阶跃函数。光滑函数与分布的乘法有明确定义，但不能由此定义任意两个分布的乘积。

例如
$$
       \delta_a^{(k)}(\varphi)=(-1)^k\varphi^{(k)}(a),
       \qquad
       g\delta_a'=g(a)\delta_a'-g'(a)\delta_a .
 \tag{75.3}
$$
后一式由展开 $(g\varphi)'(a)$ 得到；尤其需注意第二项的负号。该公式表明高阶点支撑分布依赖测试函数在相应点的导数值，而不限于函数值。

## 75.3 分段光滑函数：把每个跳跃送到它所在的点

**定理 75.1（分布导数的跳跃公式）。** 设 $a_1<\cdots<a_N$ 为有限多个分割点，$f$ 在它们确定的开区间上为 $C^1$ 函数，并在各有限端点两侧分别具有 $C^1$ 延拓。分割点上的函数值可以任取有限值，不影响 $f$ 所定义的分布。记 $f'_{\rm pw}$ 为分段经典导数（分割点取值任意），则 $f,f'_{\rm pw}$ 局部可积，且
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

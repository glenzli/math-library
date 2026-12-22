# 第二章　占据数基与固定粒子数的计数

同样三个粒子放进两个单粒子模式，若只记各模式有几个粒子，可能写出 $(3,0),(2,1),(1,2),(0,3)$。但在带标签的张量空间里，$(2,1)$ 对应的是三种不同写法。上一章的两粒子例子提醒我们：不能删掉两种写法就算完成了，得先看这三种写法的哪些线性组合具有指定的交换对称性。做完这一步，才能说明为什么每种允许的占据方式只给配分和贡献一次，以及为什么有限个模式足以容纳任意多玻色粒子，却容纳不了同样多的费米粒子。

## 2.1 从排列三个位置到排列任意多个位置

设 $H$ 是维数为 $d$ 的有限维复内积空间，$(e_j)_{j=1}^d$ 为标准正交基。一个模式指一个单粒子基方向；两个不同模式可以具有相同能量。固定粒子数 $n\in\mathbb Z_{\ge0}$，计算空间为 $\mathcal T_n=H^{\otimes n}$。位置编号用 $r$，模式编号用 $j$。当 $n\ge1$ 时，所有
$$
E_{\boldsymbol i}=e_{i_1}\otimes\cdots\otimes e_{i_n},
\qquad \boldsymbol i=(i_1,\ldots,i_n)\in\{1,\ldots,d\}^n
$$
构成标准正交基。这里的张量内积由第一章的内积公式逐次构造。约定 $\mathcal T_0=\mathbb C$、空张量为 $1$；这表示一个真空态，不是零空间。若 $d=0$ 且 $n>0$，基为空。

记 $\mathfrak S_n$ 为 $n$ 个位置的排列群。对 $\pi\in\mathfrak S_n$，令
$$
U_\pi E_{\boldsymbol i}
=e_{i_{\pi^{-1}(1)}}\otimes\cdots\otimes e_{i_{\pi^{-1}(n)}}.
$$
这将原来在位置 $r$ 的因子搬到位置 $\pi(r)$；因此 $U_\pi U_\rho=U_{\pi\rho}$。它重排标准正交基，故 $U_\pi^*=U_{\pi^{-1}}$。当 $n=0$ 时，$\mathfrak S_0$ 只有恒等排列，并在 $\mathbb C$ 上恒等作用。设 $\chi_+(\pi)=1$、$\chi_-(\pi)=\operatorname{sgn}(\pi)$，其中 $\operatorname{sgn}$ 是排列矩阵的行列式，因而 $\chi_\pm(\pi\rho)=\chi_\pm(\pi)\chi_\pm(\rho)$。

**定义 2.1（指定交换类型的空间）。** 对 $\sigma\in\{+,-\}$，令
$$
\mathcal K_{n,\sigma}
=\{v\in\mathcal T_n: U_\pi v=\chi_\sigma(\pi)v
       \text{ 对所有 }\pi\in\mathfrak S_n\text{ 成立}\}.
$$
沿用第一章的物理输入，同种玻色粒子采用 $\sigma=+$，同种费米粒子采用 $\sigma=-$。这是选取两种物理模型，不是断言所有 $n\ge3$ 时的带标签张量都是两类向量的和。

**命题 2.2（排列平均给出正交投影）。** 对任意上述 $H,n,\sigma$，
$$
\Pi_{n,\sigma}=\frac1{n!}\sum_{\pi\in\mathfrak S_n}\chi_\sigma(\pi)U_\pi
$$
是 $\mathcal T_n$ 到 $\mathcal K_{n,\sigma}$ 的正交投影。

**证明。** 左乘 $U_\rho$，再以 $\eta=\rho\pi$ 重编求和。因为 $\chi_\sigma$ 只取 $\pm1$，有 $\chi_\sigma(\pi)=\chi_\sigma(\rho)\chi_\sigma(\eta)$，从而 $U_\rho\Pi_{n,\sigma}=\chi_\sigma(\rho)\Pi_{n,\sigma}$。这证明像包含在定义 2.1 的空间里。若 $v$ 已属于该空间，每项 $\chi_\sigma(\pi)U_\pi v=\chi_\sigma(\pi)^2v=v$，故 $\Pi_{n,\sigma}v=v$，像等于该空间，算子幂等。取伴随时只把 $U_\pi$ 换成 $U_{\pi^{-1}}$，而 $\chi_\sigma(\pi^{-1})=\chi_\sigma(\pi)$，故算子自伴。自伴幂等算子是到其像的正交投影：若 $x$ 任意，$y=\Pi_{n,\sigma}v$ 在像中，则 $\langle x-\Pi_{n,\sigma}x,y\rangle=0$。

## 2.2 一种允许占据方式给出一个基向量

位置排列只改先后顺序，不改每种模式出现的次数。反过来，次数完全相同的两个张量基向量总能通过排列互相得到。因此可以先把带标签的基按次数分组，在每组里解决对称性问题。

**定义 2.3（占据数与位置轨道）。** 对给定的 $d,n$，占据数向量为 $\boldsymbol k=(k_1,\ldots,k_d)\in\mathbb Z_{\ge0}^d$，满足 $\sum_{j=1}^d k_j=n$。记 $\mathcal I(\boldsymbol k)$ 为所有满足 $\#\{r:i_r=j\}=k_j$ 的元组 $\boldsymbol i$ 组成的集合，即该占据数的位置轨道。对称模型允许所有这类占据数；反对称模型只允许每个 $k_j\le1$ 的占据数。

**定理 2.4（归一化占据数基）。** 对任意上述 $H,n$，若 $\boldsymbol k$ 是对称模型允许的占据数，令
$$
v_{\boldsymbol k,+}
=|\mathcal I(\boldsymbol k)|^{-1/2}
  \sum_{\boldsymbol i\in\mathcal I(\boldsymbol k)} E_{\boldsymbol i},
\qquad
|\mathcal I(\boldsymbol k)|=\frac{n!}{\prod_{j=1}^d k_j!}.
$$
若 $\boldsymbol k$ 是反对称模型允许的占据数，将其中出现的模式递增排成 $\boldsymbol i^0=(i_1^0<\cdots<i_n^0)$，令
$$
v_{\boldsymbol k,-}
=\frac1{\sqrt{n!}}\sum_{\pi\in\mathfrak S_n}
       \operatorname{sgn}(\pi)U_\pi E_{\boldsymbol i^0}.
$$
对各自的模型，相应的 $v_{\boldsymbol k,\sigma}$ 构成 $\mathcal K_{n,\sigma}$ 的标准正交基。

**证明。** 原张量基按 $\mathcal I(\boldsymbol k)$ 分组。各组张成的空间彼此正交，且每个 $U_\pi$ 都分别保持各组，因此可逐组判断定义 2.1 的条件。固定一组并选任一基向量作代表。从 $n!$ 个排列得到这组的全部向量；给定一个所得向量，原来每个模式 $j$ 出现的 $k_j$ 个位置可在其目标位置中任意双射，所以对应 $\prod_j k_j!$ 个排列。这给出轨道大小。

对称性要求同组所有坐标相等，因为排列可将任一基向量送到任一别的基向量；等系数向量也确实被所有排列固定。每组恰得一条直线，按轨道大小归一化即得 $v_{\boldsymbol k,+}$。反对称情形若某个模式出现至少两次，交换它在代表向量中的两个位置会固定该向量。反对称向量在这个位置轨道上的代表坐标便等于自身的负数，只能为零；其余坐标又由排列和符号从这个坐标决定，故整组不贡献。若所有模式各出现至多一次，$n!$ 个排列给出的是全体不同的基向量；定义 2.1 迫使坐标等于代表坐标乘相应排列的符号。公式中的带符号和确实反对称，重编求和即可验证；各项正交，范数是 $\sqrt{n!}$。不同组所得单位向量仍彼此正交，所以构成所述基。对于 $n=0$，两式都给出 $1\in\mathbb C$。

**推论 2.5（维数与容量）。** 若 $d\ge1$，则
$$
\dim\mathcal K_{n,+}=\binom{n+d-1}{d-1},\qquad
\dim\mathcal K_{n,-}=\binom dn,
$$
后一式在 $n>d$ 时取零。

**证明。** 按定理 2.4 数占据数。对称情形，将 $n$ 个相同圆点和 $d-1$ 个分隔符排成一列，按各段的圆点数记录占据，空段也允许；反过来每个占据数给出唯一一列，所以只需选择分隔符的位置。反对称情形只需从 $d$ 个模式中选出恰好被占据的 $n$ 个。若 $d=0$，正文约定直接给出 $n=0$ 时两维数为 $1$、$n>0$ 时皆为 $0$，无须使用对称情形的二项式。

## 2.3 能量只看占据数：固定粒子数的配分和

现在选取单粒子自伴算子 $h:H\to H$ 的标准正交本征基为上述模式，写 $he_j=\epsilon_j e_j$。能量 $\epsilon_j$ 与上一章使用相同单位。无相互作用的假设意味着总能量算子是每个位置上的同一算子之和，而不包含任何同时依赖两个位置的相互作用项。

**命题 2.6（占据数能量与正则和）。** 对任意 $n\ge1$，令
$$
A_n=\sum_{r=1}^n I_H^{\otimes(r-1)}\otimes h\otimes I_H^{\otimes(n-r)},
\qquad A_0=0\text{ 于 }\mathbb C.
$$
则 $A_n$ 在 $\mathcal K_{n,\sigma}$ 上的限制以定理 2.4 的向量为标准正交本征基，占据数 $\boldsymbol k$ 的总能量为 $E(\boldsymbol k)=\sum_j k_j\epsilon_j$。对 $\beta\ge0$，记 $w_j=\exp(-\beta\epsilon_j)$。按定义 1.8，相应的配分和为
$$
Z_n^\sigma(\beta)=\sum_{\boldsymbol k\text{ 在模型 }\sigma\text{ 中允许},\;\sum_j k_j=n}\;\prod_{j=1}^d w_j^{k_j}.
$$
特别地 $Z_0^\sigma=1$，没有允许占据数时 $Z_n^\sigma=0$。

**证明。** 每个张量基向量的本征值是 $\sum_{r=1}^n\epsilon_{i_r}$，这是 $A_n$ 的各项在相应位置直接作用的结果。它既是实数，又在同一位置轨道内相同，故 $A_n$ 自伴，并在该轨道上等于 $E(\boldsymbol k)$ 乘恒等算子。因此组内归一化占据数向量保有相同能量；它们张成定义空间，所得限制也是自伴的。对每个占据数基向量取一个 $e^{-\beta E(\boldsymbol k)}$，即得公式。不同占据数可有相同总能量，而同一个占据数的不同位置写法不再重复计数。

**例题 2.7（三颗玻色粒子在两个模式里）。** 取两个互异模式，能量分别为 $0,\varepsilon$，其中 $\varepsilon>0$。对称空间的一组归一化基由 $(3,0),(2,1),(1,2),(0,3)$ 各给一个向量。令 $q=e^{-\beta\varepsilon}$，则 $Z_3^+=1+q+q^2+q^3$。例如占据 $(2,1)$ 的基向量为
$$
v_{(2,1),+}=\frac{E_{112}+E_{121}+E_{211}}{\sqrt3},
$$
故它只给 $Z_3^+$ 贡献一个 $q$，不是 $3q$。反对称空间为零，因为第三颗粒子已无第三个模式可占；此处 $Z_3^-=0$ 不是一个可用来归一化的分母。

## 2.4 把粒子数暂时放进幂级数

逐个枚举占据数很透明，但只求 $Z_3$ 或 $Z_4$ 时，可以不列出全部占据数。以形式变量 $t$ 标记粒子数，某个模式选择占据 $k$ 次就带来 $t^k w_j^k$，再将不同模式的选择相乘。此时只操作系数，不要求给 $t$ 代入数值，更不需要假设级数收敛。

**定理 2.8（生成函数与逐阶递推）。** 固定有限的 $d$ 和 $\beta\ge0$。在实系数形式幂级数环内，
$$
G_+(t)=\sum_{n\ge0}Z_n^+(\beta)t^n=\prod_{j=1}^d (1-w_jt)^{-1},
\qquad
G_-(t)=\sum_{n\ge0}Z_n^-(\beta)t^n=\prod_{j=1}^d(1+w_jt).
$$
设 $p_\ell=\sum_{j=1}^d w_j^\ell$（$\ell\ge1$），并记 $\eta_+=1$、$\eta_-=-1$。对两种模型及每个 $n\ge1$，
$$
nZ_n^\sigma=\sum_{\ell=1}^n \eta_\sigma^{\,\ell-1}p_\ell Z_{n-\ell}^\sigma,
\qquad Z_0^\sigma=1.
$$

**证明。** 第 $j$ 个因子，玻色情形允许所有 $k_j\ge0$，其贡献是形式几何级数 $\sum_{k_j\ge0}(w_jt)^{k_j}$；费米情形只能取 $k_j=0,1$，对应 $1+w_jt$。乘积的 $t^n$ 系数恰为命题 2.6 的和。两种 $G_\sigma$ 的常数项均为 $1$，所以允许取形式逆元。对乘积作形式微分，得
$$
\frac{tG_\sigma'(t)}{G_\sigma(t)}
=\sum_{j=1}^d\frac{w_jt}{1-\eta_\sigma w_jt}
=\sum_{\ell\ge1}\eta_\sigma^{\,\ell-1}p_\ell t^\ell.
$$
将两边乘以 $G_\sigma$ 并比较 $t^n$ 系数，即为递推。$d=0$ 时，乘积为 $1$、所有幂和为零，也符合公式。

例如 $Z_1^\sigma=p_1$；再取 $n=2$，得 $Z_2^\sigma=(p_1^2+\eta_\sigma p_2)/2$，正好回到第一章的两粒子公式。形式系数回答的是固定粒子数的问题。若把 $t$ 取为正实数并将它作为实际概率权重，还需先判断这个和是否有限，且须区分总粒子数固定与仅固定平均值。这是下一章要解决的两件事。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1**　取 $d=3,n=3$。计算 $E_{112}$ 的两种排列投影以及投影范数平方。再对 $E_{123}$ 写出归一化的反对称向量，并求 $\|\Pi_{3,-}E_{123}\|^2$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2**　三种模式的能量为 $0,\varepsilon,\varepsilon$，$\varepsilon>0$，放入同种的三颗无相互作用粒子。画出或列出能量重数表，分别求 $Z_3^+,Z_3^-$。为什么费米模型的两个粒子可以具有相同的单粒子能量？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3**　只用定理 2.8 的递推，把 $Z_3^\sigma$ 写成 $p_1,p_2,p_3$ 的多项式。取 $\beta=0$ 并化简；与定理 2.4 的计数比较，检查 $d=1,2$ 的反对称情形。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4**　对费米模型，写 $Z_n^-(\beta;h)$ 以标记能量算子，记 $E_{\mathrm{fill}}=\sum_j\epsilon_j$。证明当 $0\le n\le d$ 时
$$
Z_n^-(\beta;h)=e^{-\beta E_{\mathrm{fill}}}Z_{d-n}^-(\beta;-h).
$$
对四种模式 $0,\varepsilon,3\varepsilon,4\varepsilon$，$\varepsilon>0$，用该式求 $Z_3^-(\beta;h)$。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5**　固定 $\beta>0$ 以及一个 $Z_n^\sigma>0$ 的模型。把指定模式 $j$ 的能量改为 $\epsilon_j+s$（$s$ 与 $\epsilon_j$ 同单位），其余能量及模式不变，得到配分和 $Z(s)$。用对数的一阶、二阶导数表示新正则分布下 $k_j$ 的均值与方差。再取两颗玻色粒子、三模式能量 $0,\varepsilon,\varepsilon$ 和 $e^{-\beta\varepsilon}=1/2$，求 $s=0$ 时一个指定高能模式的平均占据数。

</div>

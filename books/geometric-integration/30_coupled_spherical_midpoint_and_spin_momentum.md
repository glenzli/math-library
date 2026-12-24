# 第三十章　几个球面一起取中点，哪些交换量真的不会漂移

相互作用的自旋各自留在一张球面上，某一处的方向却会影响其他处的速度。如果只检查每个球面的独立面积，容易遗漏一条扰动从这一个球面传到另一个球面的交叉项。恰当的检查是把各球面的形式相加；本章证明真正消失的是这份总和的差，再用三自旋链区分总动量不变与能量不变。

## 30.1 同一个 Hamilton 函数给出所有内点速度

在 $M=(S^2)^N$ 上，记 $\sigma_i$ 为第 $i$ 张球面正向面积拉回到乘积所得的二形式，令 $\omega=-\sum_i\sigma_i$。若 $H$ 为耦合 Hamilton 函数，它的向量场分量是
$$
X_i(u)=u_i\times\nabla_i H(u).
$$
每一分量仍用[球面中点](29_spherical_midpoint_and_area_identity.md)的端点参数
$$
\delta_i=\tfrac h2 X_i(u),\qquad
r_i=\sqrt{1-|\delta_i|^2},\qquad
F_{\pm,i}(u)=r_i u_i\pm\delta_i .
\tag{30.1}
$$
但 $\delta_i$ 现在可以随所有 $u_j$ 变化。由紧性和近恒等逆函数论证，$F_\pm$ 在统一小步长范围内是乘积上的微分同胚。这一步仍为 $F_+\circ F_-^{-1}$，可逆性和二阶估计可逐分量展开同时成立。问题是如何比较拉回后的总形式。

## 30.2 每个球面的混合项都是一个外微分

固定一个分量，省略下标 $i$。对乘积上的两个切向 $V,W$，以 $v,w$ 记它们在这一分量的切向，并以 $A_V=\nabla_V\delta,\ A_W=\nabla_W\delta$ 记切向协变导数；即使 $v=0$，$A_V$ 也可能非零。以 $\left[\xi,\eta\right]=u\cdot(\xi\times\eta)$ 记当前切平面的面积配对。下降到这个分量，端点的导数可以写成
$$
dF_\varepsilon(V)
=(r_V-\varepsilon\langle \delta,v\rangle)u+rv+\varepsilon A_V,
\qquad \varepsilon=\pm1 .
$$
令 $\alpha(V)=[\delta,v]$。将上式和 $F_\varepsilon=ru+\varepsilon\delta$ 代入面积的三重积，符号奇项中先由法向 $ru$ 给出
$r^2([A_V,w]+[v,A_W])$。其余奇项用 $r r_V=-\langle\delta,A_V\rangle$，以及切平面内的恒等式
$$
\langle \delta,A\rangle[\delta,B]
-\langle\delta,B\rangle[\delta,A]=|\delta|^2[A,B]
$$
整理后，给出 $|\delta|^2([A_V,w]+[v,A_W])$。例如取第一切基沿 $\delta$，恒等式的左侧直接是 $|\delta|^2(A_1B_2-A_2B_1)$。相加利用 $r^2+|\delta|^2=1$，二倍奇项就是
$$
F_+^*\sigma_i-F_-^*\sigma_i
=2d\alpha_i,\qquad \alpha_i=\iota_\delta\sigma_i .
\tag{30.2}
$$
这里 $d\alpha_i(V,W)=[A_V,w]+[v,A_W]$，因为面积形式在乘积的 Levi–Civita 联络下平行，而无挠性使对 $v,w$ 求导的项在外微分里相消。

对 (30.2) 求和，$\sum_i\alpha_i=-\iota_\delta\omega=-(h/2)dH$，故两张端点映射的总辛形式拉回相同，得到乘积上的辛性。**并未**声称每张球面形式单独保持：耦合时真正保证是零的只有这些微分之和。

## 30.3 旋转对称性能精确留下总自旋，未必留下能量

若 $H$ 对所有向量同时作相同空间旋转不变，则对任意轴向量 $b$，无穷小旋转满足
$$
0=\sum_i\nabla_i H(u)\cdot(b\times u_i)
=b\cdot\sum_i u_i\times\nabla_i H(u).
$$
因此 $\sum_i X_i=0$。直接把 (30.1) 的所有端点差相加，得到离散步精确保存总自旋向量 $S(x)=\sum_i x_i$。若只有绕固定轴的旋转不变，同理得到 $S$ 在该轴上的分量精确保持。这一次的守恒读的是一步方程，而不依赖只从辛性推断会保存什么。

把两张球面用 $H(x)=\kappa x_1\cdot x_2$ 耦合时，$|S|^2=2+2x_1\cdot x_2$，所以能量也保住了。三个自旋时这个推理已经不足。选
$$
H(x)=x_1\cdot x_2+x_2\cdot x_3,
\qquad u_1=e_1,\quad u_2=e_2,\quad u_3=(0,3/5,4/5).
$$
记 $k=h/2$。有 $\delta_1=k u_1\times u_2$、$\delta_2=k u_2\times(u_1+u_3)$、$\delta_3=k u_3\times u_2$，三者之和为零；所以这两个端点确有同一个总自旋。但用两项标量积展开能量差，含 $r_2$ 的项因垂直而消失，余下
$$
H(F_+(u))-H(F_-(u))
=2(r_1-r_3)\,u_1\cdot\delta_2
=\tfrac{4h}{5}(r_1-r_3).
\tag{30.3}
$$
此时 $|\delta_1|=|k|,\ |\delta_3|=4|k|/5$，故非零小步长给 $r_1\ne r_3$。这虽然是二次的耦合能量，但各分量算术中点的尺度 $r_i$ 不同，不能套用上一章单球面的纯二次型能量结论。

## 习题

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 固定第 $i$ 个分量，取 $V$ 只作用于另一个分量，故 $v=0$；用 (30.2) 写出对应的混合面积差。为什么单查 $V,W$ 都在第 $i$ 个因子时不能得到乘积辛性？

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 若 $H(u)=\sum_i H_i(u_i)$，证明 (30.1) 的近恒等解恰为各单球面步骤的乘积。这时各 $\sigma_i$ 是否分别保持？

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 取 $H(u)=\sum_i \nu_i u_{i,3}+\sum_{i=1}^{N-1}\kappa_i u_i\cdot u_{i+1}$。直接用叉积证明 $S_3$ 守恒；若所有 $\nu_i$ 相等为 $\nu$，给出一步中整个 $\Delta S$ 的表达式。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 对两自旋的 $H=\kappa x_1\cdot x_2$，说明 $r_1=r_2$，并证明 $u_1+u_2$ 的方向与两端共同总自旋的方向相同（和非零时）。平行与反平行的状态在一步下怎样？

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 对正文三自旋的中点数据，计算 $r_1-r_3$ 的最低非零阶，再求式 (30.3) 的最低非零阶系数。为什么这个例子不与二阶方法相矛盾？

</div>

[查看本章题解](SOLUTIONS.md#第三十章)

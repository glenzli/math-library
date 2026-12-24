# 第四十二章　当对象和见证都换了一批，关系持久图怎样用共同对应控制误差

固定对象与见证两侧时，改变关系表很容易按同一坐标逐项比较。真实抽样却可能添加、删除或替换两边的点，前后表格尺寸不一样，根本没有逐项一一对应。本章允许多个对象对应同一个新对象，见证也采用自己的对应关系；只要所有被对应的对象与见证之间的关系代价变化受统一控制，就能构造双向持久交错。然后把证明简化到只抽稀见证的一边，得到单侧近似误差界，并同 Čech、Rips 滤过的几何关系对照，说明哪些半径误差是加法控制，哪些只是倍率比较。

## 42.1 两份关系表之间的交叉代价畸变

取有限非空集合 $X,Y,X',Y'$，及两份有限值表 $d:X\times Y\to[0,\infty)$、$d':X'\times Y'\to[0,\infty)$。用 $C_X\subseteq X\times X'$、$C_Y\subseteq Y\times Y'$ 表示两份对应关系，各自在两个坐标上的投影都是满射。不要求对应是双射，也不要求 $X,Y$ 自身携带度量。

定义交叉畸变

$$
\operatorname{dis}_{XY}(C_X,C_Y)=
\max_{\substack{(x,x')\in C_X\\(y,y')\in C_Y}}
\lvert d(x,y)-d'(x',y')\rvert .
\tag{42.1}
$$

最大值是对两份对应中所有组合，而不是只检查任一选定的一一匹配。设该值不超过 $\varepsilon$。分别选取单值函数 $u:X\to X'$、$v:X'\to X$，满足 $(x,u(x)),(v(x'),x')\in C_X$；并选 $a:Y\to Y'$、$b:Y'\to Y$，具有相应的 $C_Y$ 关联。对应满射保证这些选择存在。记对象侧的 Dowker 复形为 $K_t=K_X(\{d\le t\})$、$K'_t=K_{X'}(\{d'\le t\})$。

若 $\sigma$ 是 $K_t$ 的非空面，有共同见证 $y$。所有 $x\in\sigma$ 都满足 $d(x,y)\le t$。由 (42.1)，$d'(u(x),a(y))\le t+\varepsilon$，所以 $u(\sigma)$ 是 $K'_{t+\varepsilon}$ 的面（允许多个顶点映到同一个顶点）。由此得到单纯映射；反方向完全类比，

$$
U_t:K_t\to K'_{t+\varepsilon},\qquad
V_t:K'_t\to K_{t+\varepsilon}.
\tag{42.2}
$$

两份映射均来自固定的全局顶点函数，而与时间无关。故它们与各自滤过的包含映射严格交换。虽然在不同时间可以为了效率选不同见证用于证明某个面确实存在，但顶点映射本身不能随时间随意改动，否则未必得到自然交错映射。

## 42.2 组合映射不是恒等，却与包含连续

回忆两个单纯映射 $F,G:K\to L$ 若对每个面 $\sigma$，合并后的顶点集 $F(\sigma)\cup G(\sigma)$ 仍为 $L$ 的面，则称它们邻接（contiguous）。在几何实现中可对每个点作直线插值 $(1-t)|F|(x)+t|G|(x)$：因为对每个原面，两份像都在同一目标单纯形内，直线始终合法；面交界的定义相容，给出同伦。于是邻接映射诱导相同的同调映射。

对任意 $\sigma\in K_t$，选共同见证 $y$。如上一节，取 $y'=a(y)$，有 $d'(u(x),y')\le t+\varepsilon$ 对全部 $x\in\sigma$ 成立。将目标对象再映回 $v(u(x))$，注意 $(v(u(x)),u(x))\in C_X$ 且 $(y,y')\in C_Y$，因此

$$
d(v(u(x)),y)\le d'(u(x),y')+\varepsilon\le t+2\varepsilon.
$$

所有原对象 $x$ 与所有返回的对象 $v(u(x))$ 都仍由原来的同一个 $y$ 在阈值 $t+2\varepsilon$ 见证。因此 $\sigma\cup v(u(\sigma))$ 是 $K_{t+2\varepsilon}$ 中的面。于是 $V_{t+\varepsilon}U_t$ 与包含 $K_t\hookrightarrow K_{t+2\varepsilon}$ 邻接。这里无需期望 $v\circ u$ 本身为恒等，也无需要求把见证来回送两次最终回到原见证；证明直接使用原见证与一次所选的目标见证。

同理，对 $K'_t$ 的面选见证 $y'$，取原见证 $b(y')$，证明 $U_{t+\varepsilon}V_t$ 与目标侧包含邻接。应用同调函子，两个组合分别成为各自跨 $2\varepsilon$ 的结构映射，故

$$
\boxed{
H_p(K_\bullet)\text{ 与 }H_p(K'_\bullet)
\text{ 存在 }\varepsilon\text{ 交错}.
}
\tag{42.3}
$$

如果 $d,d'$ 为有限数值表且同调系数为固定域，则二者持久模均只有有限个临界时间。由[第六章](06_finite_persistence_isometry_and_induced_matching.md)的有限持久等距定理，这给出

$$
d_B(D_p(K_\bullet),D_p(K'_\bullet))\le\varepsilon .
\tag{42.4}
$$

对所有对应关系取最小畸变仍合法，因为有限集合的对应种类有限。由[上一章的自然 Dowker 对偶](41_dowker_relation_complexes_and_persistent_duality.md)，见证侧条带满足相同结论。这里直接建立交错，没有引入任何“畸变的一半”所代表的额外距离归一化；若另行定义一种将 (42.1) 除以二的距离，(42.4) 的右端应写成该距离的两倍。

当两侧集合本来相同，仅数值改变时，选对角对应即可，退化为 $\|d-d'\|_\infty$ 的稳定界。这个常数一般不能减小：取 $X=Y=X'=Y'$ 为单点，唯一数值由零改成 $\varepsilon$。原对象侧唯一零维无穷条带出生于零，修改后出生于 $\varepsilon$，两者不允许匹配对角线，所以瓶颈距离恰为 $\varepsilon$。

## 42.3 只抽样见证时，更弱的单侧条件已经足够

固定对象 $X$ 和原见证 $Y$，只保留一份非空子集 $Y_0\subseteq Y$。设存在 $\varepsilon\ge0$ 使每个原见证 $y\in Y$ 都可选择 $y_0(y)\in Y_0$，满足

$$
d(x,y_0(y))\le d(x,y)+\varepsilon
\quad\text{对全部 }x\in X.
\tag{42.5}
$$

这只是代价增加的上界，不要求绝对值误差。令 $K_t^0$ 只允许 $Y_0$ 作为见证。由于 $Y_0\subseteq Y$，有 $K_t^0\subseteq K_t$；若 $\sigma\in K_t$，其共同见证 $y$ 替换为 $y_0(y)$ 后，所有对象代价同时至多增加 $\varepsilon$，所以

$$
\boxed{K_t^0\subseteq K_t\subseteq K_{t+\varepsilon}^0.}
\tag{42.6}
$$

两份复形均在同一个对象集合的子复形中，所有包含都严格交换，不需要经过邻接同伦。对称交错可取 $K_t^0\to K_{t+\varepsilon}$ 和 $K_t\to K^0_{t+\varepsilon}$ 的包含；组合就是跨 $2\varepsilon$ 的包含，于是仍得 $d_B\le\varepsilon$。此外，一开始两份箭头的延迟其实是不对称的，一个方向为零，反方向为 $\varepsilon$。若允许整体调整时钟，可将抽样复形的时间参数前移 $\varepsilon/2$：设 $\widetilde K_t^0=K^0_{t+\varepsilon/2}$，则 (42.6) 给 $K_t\subseteq \widetilde K^0_{t+\varepsilon/2}$ 以及 $\widetilde K_t^0\subseteq K_{t+\varepsilon/2}$，故改时钟后的瓶颈界为 $\varepsilon/2$。这是另一条结论，不代表在原绝对时间上也有半误差保证。

若原表来自同一度量空间中的距离 $d(x,y)$，且 $Y_0$ 是 $Y$ 的 $\delta$ 网（每个原见证到某个保留见证的距离至多 $\delta$），三角不等式直接给 (42.5) 取 $\varepsilon=\delta$。如果原对象也换成另一批，则可使用两个对应：若所有关联的对象距离至多 $\alpha$、所有关联见证距离至多 $\beta$，且两表都用同一环境度量，则

$$
\lvert d(x,y)-d(x',y')\rvert\le d(x,x')+d(y,y')\le\alpha+\beta,
$$

所以由 (42.4) 得整体条带误差至多 $\alpha+\beta$。这种推导没有要求对象对应和见证对应必须同步选择同一人的位置；两份覆盖各自满射即可。

## 42.4 和 Čech、Rips 的比较：半径口径不能混淆

设 $X$ 是有限度量空间的一组数据点，使用 $Y=X$ 且 $d$ 为其度量，得到“数据点作见证”的对象侧 Dowker 复形。令 $\operatorname{Rips}_t(X)$ 指所有两点距离皆不超过 $t$ 的单纯形，取这一半径口径。若 $\sigma$ 是 Rips 面，选其中任何一点作为见证，它离其他点皆不超过 $t$，故 Dowker 面也成立。反过来，若存在 $y\in X$ 使所有点离 $y$ 不超过 $t$，两个点的相互距离至多 $2t$。所以

$$
\operatorname{Rips}_t(X)\subseteq K_X(\{d\le t\})
\subseteq\operatorname{Rips}_{2t}(X).
\tag{42.7}
$$

这是倍率比较而非全参数域内固定加法误差比较。特别地，当尺度可任意大时，不应直接将它说成一个固定常数的瓶颈界，除非另外控制尺度范围或重新定义参数。

如果 $X\subset M$ 是某个环境度量空间中的有限集，则环境 Čech 复形 $\operatorname{Cech}_t(X;M)$ 要求存在某个环境点 $y\in M$，使所有对象到 $y$ 距离不超过 $t$（使用闭球）。它可理解为允许所有环境位置作为见证。对有限 $Y_0\subset M$，Dowker 复形满足

$$
K_X^{Y_0}(\{d\le t\})\subseteq\operatorname{Cech}_t(X;M).
$$

若每个环境点均有一个 $Y_0$ 内的点在距离 $\delta$ 内，例如紧环境的有限 $\delta$ 网，那么同一三角不等式给反方向的阈值放宽：

$$
\operatorname{Cech}_t(X;M)\subseteq K_X^{Y_0}(\{d\le t+\delta\}).
\tag{42.8}
$$

尽管环境见证集合现在可以无限，两侧对象仍有限，包含证明及同调交错仍有效。只要对象侧每个可出现的面的出生阈值都达到（例如环境紧且距离连续），Čech 持久模在有限阈值处右连续，按通常有限区间约定可用 (42.4) 同样的证明得到 $\delta$ 瓶颈界；在非紧环境中若共同见证的下确界不必达到，则需要谨慎处理区间端点。如果只对实验区域有有限网，不是整个环境的网，也应明确共同见证可以限制在哪个区域。这个条件与上面的对象侧、见证侧自然对偶是互补的：前者保证有限采样近似环境见证的程度，后者描述给定关系表内部的两侧拓扑一致性。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 令两份单对象、单见证的表分别取值 $2,5$。求最小交叉畸变和零维瓶颈距离。若将新滤过的时间参数整体前移一，新的瓶颈距离是多少？

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 取 $X=\{x_1,x_2\}$、$Y=\{y_1,y_2\}$，原表为 $\left(\begin{smallmatrix}0&2\\2&0\end{smallmatrix}\right)$。新表只保留一个对象 $x'$、两个见证 $y'_1,y'_2$，两项均为一。令两个原对象都对应 $x'$，原见证和新见证按编号对应。计算畸变、两个对象侧的零维条带以及瓶颈距离。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 取对象两个、见证两个，数值表两列分别为 $(0,2)^T$ 和 $(1,0)^T$，只保留第二列作为唯一见证。求满足 (42.5) 的最小 $\varepsilon$，计算原表和抽样表的对象侧零维持久条带；验证原时钟与前移半步的界。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 在共同度量空间中，若原对象与新对象间的 Hausdorff 距离至多 $\alpha$，原见证与新见证间的 Hausdorff 距离至多 $\beta$，构造两份满足要求的对应，并证明条带瓶颈界不超过 $\alpha+\beta$。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 令环境为实轴、对象为 $X=\{0,2\}$，见证也只能选 $X$ 中的点。分别求这一条边第一次在环境 Čech 复形、对象见证 Dowker 复形和本章半径口径的 Rips 复形中出现的时刻。再把见证集合增添中点 $1$，Dowker 出生时刻怎样改变？

</div>

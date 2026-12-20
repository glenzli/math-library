# 第八章　上半平面与分式线性变换

把复数画成平面上的点，只看实轴上方的部分。把 $z$ 换成 $z+1$，每个点向右移一格，高度不变。换成 $1/z$ 就不一样了：在 $i$ 处试一下，$1/i=-i$，点已经跑到了实轴下面。可是在倒数前面再添一个负号，$i$ 又回到了上面。这只是点 $i$ 的巧合，还是说 $-1/z$ 能把上方的每一个点都送到上方？

平移和取倒数看起来是很不同的操作，却都能写成两个一次式的商。把分子和分母的系数各写成一行，就得到一个二阶矩阵。这样记系数有一个好处：连续做两次变换，可以用两个矩阵的乘积来记录。不过，在谈连续变换之前，得先回答两个问题：分母会不会为零？做完第一步以后，所得的点还在原来的区域里吗？

## 8.1 分母不为零，还不够

**定义 8.1（上半平面与分式记号）。** 复上半平面是集合
$$
\mathbb H=\{x+iy:x,y\in\mathbb R,\ y>0\}.
$$
对任意实矩阵 $g=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ 和 $z\in\mathbb C$，记 $j(g,z)=cz+d$。当 $j(g,z)\ne0$ 时，记
$$
gz=\frac{az+b}{cz+d}.
$$
这里 $gz$ 表示一个复数，不是矩阵与复数的通常乘积。所有满足 $\det g=ad-bc=1$ 的实二阶矩阵组成的集合记作 $\mathrm{SL}_2(\mathbb R)$。

若 $c\ne0$，分母唯一可能的零点是实数 $-d/c$，不在 $\mathbb H$ 里。但分母不为零，只说明这个商可以计算。要判断结果在实轴哪一侧，还得求它的虚部。

**命题 8.2（分母与虚部）。** 设 $g=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ 是实矩阵，且 $(c,d)\ne(0,0)$。那么对每个 $z\in\mathbb H$，$gz$ 都有定义，且
$$
\operatorname{Im}(gz)=\frac{(ad-bc)\operatorname{Im}z}{|cz+d|^2}.
$$
特别地，对任意 $g\in\mathrm{SL}_2(\mathbb R)$ 和 $z\in\mathbb H$，有
$$
\operatorname{Im}(gz)=\frac{\operatorname{Im}z}{|cz+d|^2}>0.
\tag{8.1}
$$

**证明。** 写 $z=x+iy$，其中 $y>0$。若 $c\ne0$，分母的虚部为 $cy\ne0$；若 $c=0$，分母就是非零常数 $d$。两种情况下都可以取商。

因为 $a,b,c,d$ 都是实数，取复共轭只需把分式中的 $z$ 换成 $\bar z$。于是
$$
\begin{aligned}
2i\,\operatorname{Im}(gz)
&=gz-\overline{gz}\\
&=\frac{(az+b)(c\bar z+d)-(a\bar z+b)(cz+d)}
{|cz+d|^2}\\
&=\frac{ad(z-\bar z)+bc(\bar z-z)}{|cz+d|^2}\\
&=\frac{(ad-bc)\,2i\,\operatorname{Im}z}{|cz+d|^2}.
\end{aligned}
$$
展开分子时，两项 $ac\,z\bar z$ 相消，两项 $bd$ 也相消。除以 $2i$ 即得所求公式。若 $ad-bc=1$，第二行不可能全为零，所以上述推导适用；又因为 $\operatorname{Im}z>0$，所得虚部严格为正。

行列式的符号决定像落在实轴的哪一侧，或者是否落在实轴上。即使行列式固定为 $1$，高度也未必保持不变：高度的缩放因子是 $1/|cz+d|^2$。当 $c=0$ 时，这是一个常数；当 $c\ne0$ 时，它会随输入点的位置改变。

**例题 8.3（可逆还不够，奇异也未必不能取商）。** 实矩阵可逆，是否足以保证它的分式把 $\mathbb H$ 映入 $\mathbb H$？若矩阵不可逆，分式又是否一定无定义？

**解。** 矩阵 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 可逆，行列式为 $-1$。它给出 $z\mapsto1/z$，把 $i$ 送到 $-i$；命题 8.2 还说明，它把每个上半平面点都送到下半平面。反过来，矩阵 $\begin{pmatrix}1&0\\1&0\end{pmatrix}$ 的行列式为零，但它的分式是 $z/z$。由于 $\mathbb H$ 不含 $0$，这个分式在 $\mathbb H$ 上处处有定义，只是恒等于实数 $1$。原分式在 $0$ 仍然无定义，不能因为约分后得到 $1$，就说原式在那里也可以代入。如果矩阵的第二行全为零，则分母恒为零，这才是处处不能取商的情形。

## 8.2 矩阵相乘就是变换复合

先确认这些矩阵能在乘法下组成群。这里用到初等矩阵代数中的事实：实二阶矩阵的乘法满足结合律，以单位矩阵 $I$ 为单位，并且对任意两个这样的矩阵有 $\det(gh)=\det g\det h$。因此，行列式为 $1$ 的矩阵相乘后行列式仍为 $1$，而 $I$ 也属于这个集合。若 $g=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ 的行列式为 $1$，则
$$
g^{-1}=\begin{pmatrix}d&-b\\-c&a\end{pmatrix}.
$$
把右边的矩阵同 $g$ 分别作左乘和右乘，所得矩阵的对角元都是 $ad-bc=1$，其余两项都是 $0$。右边矩阵本身的行列式也是 $1$。由此，$\mathrm{SL}_2(\mathbb R)$ 是一个群。

上半平面连零点都不包含，并不是复向量空间。这里不要求 $z\mapsto gz$ 是线性映射。我们关心的是，能否用群乘法记录这些点变换的接续施行。

**定义 8.4（左作用与核）。** 设 $G$ 是单位元为 $e$ 的群，$X$ 是集合。映射 $G\times X\to X$，$(g,x)\mapsto gx$，若对所有 $g,h\in G$ 和 $x\in X$ 满足 $ex=x$ 和 $g(hx)=(gh)x$，就称为 $G$ 在 $X$ 上的左作用。这个作用的核是集合
$$
\{g\in G:\ \forall x\in X,\ gx=x\}.
$$

**命题 8.5（乘积、复合与分母）。** 对任意 $g,h\in\mathrm{SL}_2(\mathbb R)$ 和 $z\in\mathbb H$，有 $Iz=z$、$g(hz)=(gh)z$，并且
$$
j(gh,z)=j(g,hz)\,j(h,z).
\tag{8.2}
$$
因此，定义 8.1 中的分式给出 $\mathrm{SL}_2(\mathbb R)$ 在 $\mathbb H$ 上的左作用。每个 $z\mapsto gz$ 都是 $\mathbb H$ 到自身的双射，逆映射为 $z\mapsto g^{-1}z$。

**证明。** 由命题 8.2，$hz$ 在 $\mathbb H$ 内，且各步所需的分母都不为零。对任意 $\xi\in\mathbb H$，把它记在列向量 $v_\xi=\begin{pmatrix}\xi\\1\end{pmatrix}$ 的第一个坐标中。矩阵乘法给出
$$
g v_z=\begin{pmatrix}az+b\\cz+d\end{pmatrix}
=j(g,z)\,v_{gz}.
$$
也就是说，第二个坐标正是分母。把两个坐标同除以它，列向量便又以 $1$ 为第二个坐标，第一个坐标就是所求的分式。连续乘两个矩阵时，
$$
(gh)v_z=g(hv_z)=j(h,z)\,g v_{hz}
=j(h,z)j(g,hz)\,v_{g(hz)}.
$$
另一方面，直接用矩阵 $gh$ 得到 $(gh)v_z=j(gh,z)v_{(gh)z}$。比较第二个坐标，得到式 (8.2)；再比较第一个坐标，并除以非零的 $j(gh,z)$，就得到 $g(hz)=(gh)z$。

将 $I$ 的系数代入定义 8.1 得 $Iz=z$，所以定义 8.4 的两个条件都成立。分别对 $gg^{-1}=I$ 和 $g^{-1}g=I$ 应用复合公式，便知两个点变换互为逆映射。

因此，$gh$ 作用在点上时，先做的是右边的 $h$。那么，知道每个点的像，能不能反过来确定矩阵？至少有一种区别看不出来：分子和分母同时变号，商保持不变，而 $g$ 与 $-g$ 的行列式都是 $1$。

**命题 8.6（作用的核）。** 命题 8.5 所给左作用的核恰为 $\{I,-I\}$。因而对任意 $g,h\in\mathrm{SL}_2(\mathbb R)$，等式 $gz=hz$ 对所有 $z\in\mathbb H$ 成立，当且仅当 $g=h$ 或 $g=-h$。

**证明。** $I$ 固定每个点，$-I$ 给出的分式是 $(-z)/(-1)=z$，所以两者都在核中。反过来，若 $g$ 固定 $\mathbb H$ 中的每个点，由命题 8.2 可以把 $gz=z$ 乘以非零分母，得到
$$
cz^2+(d-a)z-b=0
\qquad (z\in\mathbb H).
$$
代入 $z=it$，其中 $t>0$。虚部为 $(d-a)t$，故 $d=a$；实部为 $-ct^2-b$，取 $t=1$ 和 $t=2$ 得 $c=b=0$。于是 $1=ad-bc=a^2$，所以 $g=I$ 或 $g=-I$。

最后，按命题 8.5，在 $gz=hz$ 两边施行 $h^{-1}$，可知这两个变换处处相等，当且仅当 $h^{-1}g$ 固定每个点。由刚证明的核的结论，这又等价于 $h^{-1}g=\pm I$，即 $g=\pm h$。

## 8.3 倒数加负号与平移

核的定义要求一个矩阵固定**每一个点**。只固定某一个点，是另一回事。下面把这一区别和变换的复合顺序放在同一个例题中看。

**例题 8.7（变换 $S$ 与 $T$）。** 设
$$
S=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\qquad
T=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
$$
写出它们在 $\mathbb H$ 上的作用，求各自的不动点，比较 $(ST)i$ 与 $(TS)i$，并说明连续做两次 $S$ 会发生什么。

**解。** 两个矩阵的行列式都是 $1$。由定义 8.1，对 $z=x+iy\in\mathbb H$ 有
$$
Sz=-\frac1z=\frac{-x+iy}{x^2+y^2},
\qquad
Tz=z+1.
$$
$T$ 只把点向右移一个单位，不改变高度，因此没有不动点。$S$ 把虚轴上的 $iy$ 送到 $i/y$。在整个 $\mathbb H$ 中，由于 $z\ne0$，等式 $Sz=z$ 等价于 $z^2=-1$。两个根 $i,-i$ 中只有 $i$ 属于 $\mathbb H$，所以 $i$ 是 $S$ 唯一的不动点。

由命题 8.5，$ST$ 先做 $T$，再做 $S$；$TS$ 则相反。因此
$$
(ST)i=-\frac1{1+i}=\frac{-1+i}{2},
\qquad
(TS)i=Ti=1+i.
$$
两种顺序在 $i$ 处已经给出不同的结果。直接相乘得到 $S^2=-I$，所以由命题 8.5 和 8.6，对每个 $z\in\mathbb H$ 都有 $S(Sz)=z$。注意，这并不意味着 $S$ 自己在核中，也不意味着两步可以在所有边界点上施行：在实轴上的 $0$ 处，第一步 $-1/z$ 就没有定义。

## 8.4 整数矩阵怎样组织上半平面上的点

现在限制的是矩阵的系数，而不是输入的点。即使只允许整数矩阵，输入仍然可以是上半平面中的任意复数。这样的限制改变了哪些点能由允许的变换互相到达。

**定义 8.8（整数矩阵与轨道）。** 记
$$
\Gamma=\mathrm{SL}_2(\mathbb Z)
=\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}:
a,b,c,d\in\mathbb Z,\ ad-bc=1\right\}.
$$
对 $z\in\mathbb H$，集合 $\Gamma z=\{\gamma z:\gamma\in\Gamma\}$ 称为 $z$ 的 $\Gamma$ 轨道。对 $z,w\in\mathbb H$，写 $z\sim w$ 表示 $w\in\Gamma z$。

**命题 8.9（子群与等价关系）。** $\Gamma$ 是 $\mathrm{SL}_2(\mathbb R)$ 的子群，命题 8.5 的左作用限制为 $\Gamma$ 在 $\mathbb H$ 上的左作用。关系 $\sim$ 是 $\mathbb H$ 上的等价关系，$z$ 的等价类就是 $\Gamma z$。

**证明。** 单位矩阵有整数系数，两个整数矩阵相乘所得的系数仍是整数，且行列式仍为 $1$。8.2 节的逆矩阵公式说明，行列式为 $1$ 的整数矩阵的逆也有整数系数。这证明了子群结论，因而命题 8.5 的作用等式对 $\Gamma$ 中的元素仍成立。对任意 $z\in\mathbb H$，有 $Iz=z$，故 $z\sim z$。若 $w=\gamma z$，则 $z=\gamma^{-1}w$，故 $w\sim z$。若另有 $u=\eta w$，其中 $\gamma,\eta\in\Gamma$，则 $u=(\eta\gamma)z$，故 $z\sim u$。等价类与轨道相同，正是定义 8.8 中关系 $\sim$ 的含义。

于是可以把一整条轨道看作一个几何对象，而把轨道中的各个点看作它的不同代表。例题 8.7 的 $S,T$ 都属于 $\Gamma$，所以 $z+1$ 和 $-1/z$ 都与 $z$ 代表同一条轨道。但这并不是说整个上半平面只有一条轨道。

**例题 8.10（无穷多个点，仍不是整个上半平面）。** 给出 $\Gamma i$ 中无穷多个不同的点，并判断 $2i$ 是否在其中。若改用 $\mathrm{SL}_2(\mathbb R)$，$i$ 能否被送到 $2i$？

**解。** 对每个 $n\in\mathbb Z$，矩阵 $\begin{pmatrix}1&n\\0&1\end{pmatrix}$ 属于 $\Gamma$，把 $i$ 送到 $n+i$。这些点两两不同。另一方面，若 $\gamma\in\Gamma$ 的第二行为 $(c,d)$，由命题 8.2，
$$
\operatorname{Im}(\gamma i)=\frac{1}{|ci+d|^2}
=\frac{1}{c^2+d^2}\le 1.
$$
不等式来自 $c,d$ 是整数且不同时为零。因此 $2i\notin\Gamma i$。允许用实矩阵时，$\begin{pmatrix}\sqrt2&0\\0&1/\sqrt2\end{pmatrix}$ 的行列式为 $1$，其分式是 $z\mapsto 2z$，所以它把 $i$ 送到 $2i$。

轨道也说明了为什么研究模形式之前，要先弄清整数矩阵的作用。假如一个函数 $f:\mathbb H\to\mathbb C$ 满足 $f(\gamma z)=f(z)$，那么用 $f(z)$ 给轨道 $\Gamma z$ 赋值就不依赖代表的选择。反过来，只要函数值只取决于轨道，就必然满足这个等式。对整数权 $k$，通常的变换条件不再要求同一轨道上的值相等，而是规定怎样换算：
$$
f(\gamma z)=(cz+d)^k f(z)
\qquad
\left(\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma,\ z\in\mathbb H\right).
\tag{8.3}
$$
当 $k=0$ 时，这正是轨道上的不变性。对任意整权，先按 $h$ 换算，再按 $g$ 换算，所得因子为 $j(g,hz)^k j(h,z)^k$；由命题 8.5 的式 (8.2)，这正是一步按 $gh$ 换算的因子。特别地，$T$ 给出周期关系 $f(z+1)=f(z)$，而 $S$ 给出 $f(-1/z)=z^k f(z)$。这些等式只描述变换条件；全纯模形式还有在 $\mathbb H$ 上全纯以及在无穷远处的解析条件。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1**　设 $A=\begin{pmatrix}2&1\\1&1\end{pmatrix}$，$z=-1+2i$。直接计算 $Az$，再用命题 8.2 独立核对它的虚部。$A$ 的分式在哪个实数处没有定义？

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2**　取例题 8.7 中的 $S,T$，令 $U=ST$。计算 $U,U^2,U^3$，证明把变换 $z\mapsto Uz$ 复合三次得到恒等映射，而复合一次或两次都不是恒等映射。求 $U$ 在 $\mathbb H$ 中的全部不动点。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3**　给定任意 $w=u+iv\in\mathbb H$。先证明恰有一个第二行为 $(0,d)$ 且 $d>0$ 的矩阵 $g_w\in\mathrm{SL}_2(\mathbb R)$ 满足 $g_w i=w$，并写出它。再去掉对第二行的限制，刻画所有满足 $gi=w$ 的 $g\in\mathrm{SL}_2(\mathbb R)$。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4**　设 $z=x+iy\in\mathbb H$，$y>1$，且 $\gamma\in\Gamma=\mathrm{SL}_2(\mathbb Z)$。证明 $\operatorname{Im}(\gamma z)>1$ 当且仅当存在 $n\in\mathbb Z$ 使得
$$
\gamma=\pm\begin{pmatrix}1&n\\0&1\end{pmatrix}.
$$
若把条件 $y>1$ 改为 $y\ge1$，并把结论中的 $\operatorname{Im}(\gamma z)>1$ 改为 $\operatorname{Im}(\gamma z)\ge1$，这个等价关系还成立吗？

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5**　设 $k\in\mathbb Z$，函数 $f:\mathbb H\to\mathbb C$ 对所有 $\gamma\in\Gamma$ 和 $z\in\mathbb H$ 满足式 (8.3)，不另假设 $f$ 全纯。证明：若 $k$ 为奇数，则 $f$ 恒为零；若 $k\equiv2\pmod4$，则 $f(i)=0$。指出两条论证分别用了哪个矩阵，以及它们固定的点有何不同。

</div>

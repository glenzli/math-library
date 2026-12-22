# 第六章　换一个惯性系，哪些事件的先后不会翻转

两盏相隔很远的灯，在一个惯性系中可以同时闪一下，换到另一个惯性系却不一定同时。那么一束光先出发、过一段时间才到达，这两件事能不能也换出相反的先后？第三章沿一条直线回答了同时性；本章在任意空间维数中用同一套判据判断事件能否通过一条未来指向的轨迹相连，并把一般的保未来 Lorentz 变换分解为一次 boost 和一个空间正交变换。

## 6.1 可以连到的事件组成一个锥

用长度坐标 $T=ct$，其中 $c>0$，把时间和空间放在同一单位下。写 $U=(T,\mathbf x)\in\mathbb R\times\mathbb R^d$，对 $V=(S,\mathbf y)$ 定义
$$
g(U,V)=TS-\mathbf x\cdot\mathbf y,\qquad q(U)=g(U,U).
$$
这是第一章正时间项的符号约定。非零向量在 $q$ 为正、零、负时分别称为类时、类光、类空。**定义 6.1（未来因果锥与偏序）。** 令
$$
C^+=\{(T,\mathbf x): T\ge|\mathbf x|\}.
$$
其中非零点有 $T>0$；边界的非零向量正是未来指向的类光向量。对时空事件 $A,B$，记 $A\preceq B$，当且仅当 $B-A\in C^+$。零向量留在 $C^+$ 中，使每个事件都可与自己比较。

**命题 6.2（锥的偏序与路径判据）。** $\preceq$ 是偏序。若允许分段 $C^1$ 的连续曲线在每段内部的速度向量落在 $C^+$ 中（允许暂时为零），那么 $A\preceq B$ 恰好等价于存在这种未来因果曲线从 $A$ 到 $B$。若 $B-A$ 非零且类光，所有这样的曲线都沿同一条光直线，只能改变参数推进的速率。

**证明。** 若 $U,V\in C^+$，空间分量的三角不等式给出 $|\mathbf x+\mathbf y|\le T+S$，所以 $U+V\in C^+$，得到传递性。$C^+\cap(-C^+)=\{0\}$ 给反对称性；自反性由定义直接得到。对于一条允许的曲线，分段积分给出
$$
|\mathbf x_B-\mathbf x_A|\le\int|\dot{\mathbf x}(s)|\,ds
\le\int\dot T(s)\,ds=T_B-T_A .
$$
若 $A\preceq B$，则直线段具有常速度 $B-A$，给出反向构造，包括 $A=B$ 时的常值路径。

最后若 $B-A=(\Delta T,\Delta\mathbf x)$ 非零且类光，置 $\mathbf n=\Delta\mathbf x/\Delta T$，则 $\mathbf n$ 是单位向量，而 $\dot T-\mathbf n\cdot\dot{\mathbf x}$ 在每个光滑段内非负。其积分为 $\Delta T-\mathbf n\cdot\Delta\mathbf x=0$，故它在各段内部都为零。由 $\mathbf n\cdot\dot{\mathbf x}\le|\dot{\mathbf x}|\le\dot T$ 及等号情形，必有 $\dot{\mathbf x}=\dot T\,\mathbf n$，零速度也满足这式。积分后整条曲线在相应的光直线上，且 $T$ 不减。

这给出几何意义下的「可以相连」，并不声称发生在锥内的两件事已经在物理上互为原因。若事件之间类空，偏序不比较它们的先后；它们坐标时间的先后可以随惯性系变化。

## 6.2 沿任意方向的纯 boost

**定义 6.3（由新系速度指定 boost）。** 记 $\boldsymbol\beta=\mathbf v/c$ 为新系原点相对于旧系的速度参数，$|\boldsymbol\beta|<1$。若参数为零，令 $B_{\boldsymbol\beta}=I$。否则令 $b=|\boldsymbol\beta|$、$\mathbf e=\boldsymbol\beta/b$、$\gamma_b=(1-b^2)^{-1/2}$。把空间位移分为沿轴的标量 $x_\parallel=\mathbf e\cdot\mathbf x$ 与垂直向量 $\mathbf x_\perp=\mathbf x-x_\parallel\mathbf e$，定义
$$
T'=\gamma_b(T-bx_\parallel),\qquad
x_\parallel'=\gamma_b(x_\parallel-bT),\qquad
\mathbf x_\perp'=\mathbf x_\perp .
\tag{6.1}
$$
这个负号约定与第四章按新系原点速度书写的一致。若用一条预先指定的有向轴而不是随速度换轴，只需把 $b$ 改成在该轴上的有符号分量。

**命题 6.4（纯 boost 保持未来锥）。** $B_{\boldsymbol\beta}$ 保持 $g$，行列式为 $1$，逆是 $B_{-\boldsymbol\beta}$，且 $B_{\boldsymbol\beta}C^+=C^+$。在 $A,B$ 之间应用同一变换与同一平移不会改变 $A\preceq B$。

**证明。** 由式（6.1），$T'^2-(x_\parallel')^2=T^2-x_\parallel^2$；垂直分量没有变化，故保持 $q$，再极化便保持 $g$。二维块的行列式为 $\gamma_b^2(1-b^2)=1$，其他轴不动。将沿同一有向轴的参数反号，两块矩阵互为逆。对 $C^+$ 中非零向量，$T-bx_\parallel\ge (1-b)T>0$，故变换保持未来一侧；对逆变换同样成立，所以不是只保包含。事件差消去共同平移项。

**例题 6.5（同一位移的静止或同时描述）。** 对非零类时位移 $(T,\mathbf x)$ 取 $\boldsymbol\beta=\mathbf x/T$，在新系中它的空间分量为零。若改为类空位移，则 $\mathbf x\ne0$，取 $\boldsymbol\beta=(T/|\mathbf x|^2)\mathbf x$，有 $|\boldsymbol\beta|<1$，并给 $T'=\gamma_b(T-\boldsymbol\beta\cdot\mathbf x)=0$。沿 $\mathbf x$ 的单位方向把速度参数在该值附近稍调大、稍调小，就得到相反的时间次序。非零类光位移不能变成同时或同地：否则保持 $q=0$ 会迫使整个变换后向量为零。

## 6.3 一般保未来变换为什么能这样分解

**定理 6.6（纯 boost 与空间正交变换分解）。** 设 $L$ 为保持 $g$ 的实线性变换，$e_0=(1,\mathbf 0)$。以下两条件等价：

1. $L$ 保持未来锥，即 $LC^+=C^+$；
2. $Le_0$ 的时间分量为正。

成立时，存在唯一的 $|\boldsymbol\beta|<1$ 与 $R\in O(d)$，使
$$
L=B_{-\boldsymbol\beta}\begin{pmatrix}1&0\\0&R\end{pmatrix}.
\tag{6.2}
$$
其中 $\boldsymbol\beta$ 是 $Le_0$ 的空间分量除以其时间分量，$\det L=\det R$。因此当 $\det L=1$ 时，$R$ 是保取向的空间正交变换；没有给定行列式条件时，也允许空间反射。

**证明。** 保持非退化的 $g$ 使 $L$ 可逆。第一条件显然推出第二条件。反过来设 $Le_0=(a,\mathbf w)$ 且 $a>0$。由 $g(Le_0,Le_0)=1$ 得 $a^2-|\mathbf w|^2=1$。取 $\boldsymbol\beta=\mathbf w/a$，则 $|\boldsymbol\beta|<1$；式（6.1）给 $B_{\boldsymbol\beta}Le_0=e_0$。令 $M=B_{\boldsymbol\beta}L$，它固定 $e_0$。若 $V$ 的时间分量是零，则 $g(MV,e_0)=g(MV,Me_0)=g(V,e_0)=0$，故 $M$ 保持纯空间子空间。在这子空间中 $g$ 是负的欧氏内积，故该处的限制是某个 $R\in O(d)$。时间轴上的作用已是恒等，得到式（6.2）。右边两个因子都保未来锥，所以第二条件推出第一条件。反过来，从式（6.2）作用到 $e_0$ 得到 $(\gamma_b,\gamma_b\boldsymbol\beta)$，这决定了 $\boldsymbol\beta$，再左乘 $B_{\boldsymbol\beta}$ 得到唯一的 $R$。行列式等式由命题 6.4 直接得出。

两次不同轴的换系仍然属于这一类，但复合后的 $R$ 不一定是恒等。把时间轴的方向找到，只确定了式（6.2）中的 boost；空间各轴沿什么方向，还需要第二个因子。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　在平坦的 $1+2$ 维时空中，取位移 $(7,1,4)$。新系沿第一条空间轴以 $3c/5$ 运动，求变换后的位移并直接核对平方间隔与时向。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　取 $A=(0,0,0)$、$B=(6,2,0)$。对所有满足 $A\preceq C\preceq B$ 的事件 $C=(T,X,Y)$，求 $|Y|$ 的最大值及取到最大值的事件。可把连接两端所需的最小时间写为两个欧氏距离之和。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　证明两个非零未来类光向量的和是未来类时向量，当且仅当两者不是同一条正射线上的向量。再说明，为何有一次真正改变空间方向的两段光路，不会与一条光直达路径拥有同一对端点。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　令 $L(T,x,y)=(5T/4-3y/4,\ 3T/4-5y/4,\ x)$。计算它的式（6.2）分解，并由分解核对它保未来且 $\det L=1$。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　对类空位移 $V=(2,3,4)$，新系沿空间单位方向 $(3/5,4/5)$ 运动。分别取该轴上的速度参数 $0,2/5,3/5$，求三种视角下的时间坐标差，解释事件的次序为何能翻转。

</div>

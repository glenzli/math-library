# 第一章　从左 Leibniz 恒等式得到李商

若一个矩阵 $x$ 对其他矩阵取交换子，运算 $[x,-]$ 会像求导一样作用在另一个交换子上。在一般括号代数中，可以保留这个规则，而让 $[x,x]$ 成为非零元素。下面先检查这样的自括号究竟能出现在哪个位置，再把所有自括号组成的线性空间商掉。所得商把从原代数到任何李代数的映射统一起来。

## 1.1 左括号给出导子

设 $k$ 为任意域，$L$ 为带双线性括号 $[-,-]$ 的 $k$-向量空间。若对任意 $x,y,z\in L$ 有
$$
[x,[y,z]]=[[x,y],z]+[y,[x,z]],
\tag{1.1}
$$
称 $L$ 为**左 Leibniz 代数**。固定 $x$ 后，$\lambda_x(y)=[x,y]$ 满足式 (1.1) 给出的乘法规则，故是括号代数的导子。取域的任意特征时，李代数约定为双线性、满足 $[x,x]=0$ 的交错括号及 Jacobi 恒等式。一个李代数满足式 (1.1)，因为交错蕴含 $[y,x]=-[x,y]$，把 Jacobi 恒等式移项即可。

例如取 $L=ka\oplus kb$，规定 $[a,b]=b$，其余基元素的括号为零。若 $x=\alpha a+\beta b,\ y=\gamma a+\delta b,\ z=\eta a+\theta b$，则 $[y,z]=\gamma\theta b$，故 $[x,[y,z]]=\alpha\gamma\theta b$。因 $[x,y]\in kb$，第一项 $[[x,y],z]$ 为零，而第二项 $[y,[x,z]]=\gamma\alpha\theta b$，所以式 (1.1) 成立。另一方面 $[a+b,a+b]=b\ne0$，这个代数不是李代数。

**定义 1.1（理想与左零化子）。** 子空间 $I\subseteq L$ 若同时满足 $[L,I]\subseteq I$ 和 $[I,L]\subseteq I$，称为理想。此时商空间可用代表定义括号，因为更换任一代表所增加的项都在 $I$ 中。记
$$
Z_{\ell}(L)=\{x\in L:[x,z]=0\text{ 对所有 }z\in L\}
$$
为左零化子。用“左”是因为这里把 $x$ 放在括号的首个位置。

## 1.2 自括号生成的空间为何已经是理想

记
$$
I_L=\operatorname{span}_k\{[x,x]:x\in L\}.
$$

**定理 1.2（平方理想）。** 在任意左 Leibniz 代数中，$I_L$ 是理想且 $I_L\subseteq Z_\ell(L)$。此外 $Z_\ell(L)$ 本身是理想。

**证明。** 在式 (1.1) 令 $y=x$。两边都含 $[x,[x,z]]$，消去即得 $[[x,x],z]=0$。这对每个 $x,z$ 成立，由线性性知 $[I_L,L]=0$。另一方面
$$
[y,[x,x]]=[[y,x],x]+[x,[y,x]] .
$$
对任意 $u,v$，对称项 $[u,v]+[v,u]$ 等于
$$
[u+v,u+v]-[u,u]-[v,v].
$$
所以对称项属于 $I_L$。取 $u=[y,x]$、$v=x$，得到 $[y,[x,x]]\in I_L$，从而 $[L,I_L]\subseteq I_L$。这没有除以 $2$。

为证最后一句，若 $a\in Z_\ell(L)$，则 $[a,z]=0$ 对所有 $z$。式 (1.1) 给出
$$
[[x,a],z]=[x,[a,z]]-[a,[x,z]]=0.
$$
故 $[x,a]\in Z_\ell(L)$，而 $[a,x]=0$，得到它对两侧括号都封闭。$\square$

**例 1.3（平方空间可能更小）。** 在刚才的 $ka\oplus kb$ 例中增添一个与全部元素的两侧括号都为零的基向量 $c$。此时 $I_L=kb$，但 $Z_\ell(L)=kb\oplus kc$，因为左乘一个向量的效果只由其 $a$ 系数决定。$c$ 并不是任一自括号的线性组合。

## 1.3 李商及其左乘表示

**定理 1.4（通用李商）。** 商空间 $L_{\mathrm{Lie}}=L/I_L$ 上的诱导括号是李括号。任意到李代数的线性保括号映射 $\varphi:L\to\mathfrak h$ 都唯一经 $L\to L_{\mathrm{Lie}}$ 因子化为李代数同态。于是 $I_L$ 是使商成为李代数所需杀掉的最小理想。

**证明。** 定理 1.2 使商括号良定义。平方全被杀掉，所以该括号交错。由双线性，$0=[u+v,u+v]$ 给出反对称式 $[u,v]+[v,u]=0$，这个等式在特征 $2$ 下也成立。在商中式 (1.1) 仍成立。将其移项并用反对称写成
$$
[x,[y,z]]+[y,[z,x]]+[z,[x,y]]=0,
$$
就是 Jacobi 恒等式。

任意 $\varphi$ 都有 $\varphi([x,x])=[\varphi(x),\varphi(x)]=0$，因此消去整个 $I_L$，唯一诱导商上的线性保括号映射。若 $J$ 是使 $L/J$ 为李代数的理想，投影映射也必须消去 $I_L$，所以 $I_L\subseteq J$。这给出最小性。$\square$

**命题 1.5（左乘的交换子）。** 对 $\lambda_x(y)=[x,y]$，在 $\operatorname{End}_k(L)$ 中有
$$
[\lambda_x,\lambda_y]=\lambda_{[x,y]}.
\tag{1.2}
$$
故左乘给出 $L_{\mathrm{Lie}}$ 在 $L$ 上的李代数表示，其表示核是 $Z_\ell(L)/I_L$。

**证明。** 把式 (1.2) 的左侧作用在 $z$，得 $[x,[y,z]]-[y,[x,z]]=[[x,y],z]$，就是右侧。由于 $\lambda_x=0$ 当且仅当 $x\in Z_\ell(L)$，定理 1.2 保证 $I_L$ 被消去。于是 $\bar x\mapsto\lambda_x$ 是良定义的李代数表示，其核是所述商空间。$\square$

## 习题

[本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="leib-01-two-dimensional">

**1.1。** 对 §1.1 的 $ka\oplus kb$ 代数，求 $\lambda_a,\lambda_b$ 在基 $(a,b)$ 下的矩阵，并求 $I_L,Z_\ell(L),L_{\mathrm{Lie}}$。

</div>

<div data-mb-exercise="leib-01-opposite-convention">

**1.2。** 定义反括号 $\{x,y\}=[y,x]$，由式 (1.1) 推出
$$
\{\{x,y\},z\}=\{\{x,z\},y\}+\{x,\{y,z\}\}.
$$
说明反括号的平方空间与原来的 $I_L$ 有何关系。

</div>

<div data-mb-exercise="leib-01-products">

**1.3。** 对逐坐标取括号的直积 $L\times M$，求平方空间及其李商。说明怎样得到只在一个坐标中非零的平方。

</div>

<div data-mb-exercise="leib-01-derivations">

**1.4。** 若 $D$ 是 $L$ 的导子，证明 $D(I_L)\subseteq I_L$，又证明 $D\lambda_x-\lambda_x D=\lambda_{D(x)}$。因此 $D$ 在李商上诱导哪类映射？

</div>

<div data-mb-exercise="leib-01-characteristic-two">

**1.5。** 在 $\mathbb F_2 a\oplus\mathbb F_2 b$ 上，只规定 $[a,a]=b$ 为唯一非零的基元括号。验证它是左 Leibniz 代数，且满足 $[x,y]=-[y,x]$，却不是李代数。求它的李商。

</div>

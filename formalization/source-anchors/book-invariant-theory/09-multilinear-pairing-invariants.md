# #h-09a873bf55855fcb 向量与协向量的多线性配对不变量

教材来源为 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的 `books/invariant-theory/11_tensor_commutants_and_gl_pairing_invariants.md` 第 29–34 行，对应定理 11.3 使用的多线性配对结论。

命题 #h-8f9cb189f0a84d3f（向量与协向量的多线性配对不变量）：设 $V$ 为有限维复向量空间，$T=V^{\otimes d}$。定义 $F_A(v,\phi)=(\phi_1\otimes\cdots\otimes\phi_d)(A(v_1\otimes\cdots\otimes v_d))$，其中 $A\in\operatorname{End}(T)$，$(v_1,\ldots,v_d)\in V^d$，$(\phi_1,\ldots,\phi_d)\in (V^*)^d$。$A\mapsto F_A$ 是到这 $2d$ 个变量的复多线性标量形式的线性同构。$F_A$ 在 $v_i\mapsto gv_i$、$\phi_i\mapsto \phi_i\circ g^{-1}$ 下不变，当且仅当 $A$ 与所有 $g^{\otimes d}$（$g\in GL(V)$）交换。因此不变形式恰为 $\prod_{i=1}^d\phi_i(v_{\sigma(i)})$（$\sigma\in S_d$）的复线性张成。

证明：分别使用两组变量的张量积泛性质，多线性形式等价于 $T$ 与 $(V^*)^{\otimes d}$ 上的双线性配对。有限维时，标准张量对偶同构 $(V^*)^{\otimes d}\cong T^*$ 和求值同构 $(T^*)^*\cong T$ 把这个配对唯一表示为一个算子 $A$ 给出的 $F_A$。

令 $G=g^{\otimes d}$。由张量对偶配对的求值规则，把 $\phi_i$ 全部换成 $\phi_i\circ g^{-1}$，等于把原来的张量协向量作用在 $G^{-1}$ 之后。因此变换后的形式是 $F_{G^{-1}AG}$。上述线性同构把形式的相等转成算子的相等，故不变性恰好对应 $G^{-1}AG=A$，也就是 $GA=AG$。

由定理 11.2，满足这些交换关系的算子是位置置换的线性组合。对 $P_{\sigma^{-1}}$ 使用 $F_A$ 的公式，把第 $i$ 个协向量与第 $\sigma(i)$ 个向量配对，得到所示乘积。线性同构于是把置换算子的张成精确送到配对乘积的张成。$d=0$ 时乘积为空积 $1$。

定理 11.3 的其余部分还需对不变多项式作多重齐次分解和标量权重比较，再作多次极化及对角专化。

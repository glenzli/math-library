# #h-5f4a1f0536995865 二元三次型的 Hessian 与三重根

教材来源为 Git 修订 `488e2af52aa0e342141faec5b8a74840a212cb25` 的 `books/invariant-theory/17_binary_cubic_brackets_discriminant_and_null_fiber.md` 第 50–54 行；第 30–34 行给出 Hessian 的归一化与系数。

命题 #h-43a07ee8c5d70ec5（Hessian 的判别式与三重根）。对于复数域上的实际二元三次型 $f$，令 $K_f=\frac14\det D^2_{x,y} f$。则 $\Delta_2(K_f)=-3\Delta_3(f)$，而 $K_f=0$ 当且仅当 $f=0$ 或 $f$ 是一个非零线性型的立方。

**证明。** 逐项求两次偏导并取行列式。若 $f=A x^3+B x^2y+Cxy^2+D y^3$，所得 $K_f$ 的普通系数依次为 $3AC-B^2,9AD-BC,3BD-C^2$。代入普通二次判别式并整理即得 $\Delta_2(K_f)=-3\Delta_3(f)$。对 $f=\ell_u^2\ell_v$，相同计算化成 $K_f=-[u,v]^2\ell_u^2$，其中 $[u,v]=u_0v_1-v_0u_1$。若 $f\ne0$ 且 $K_f=0$，判别式恒等式和括号命题给出两个非零线性型，写成这样的平方因子分解。上式迫使括号为零，故 $\ell_v=t\ell_u$ 且 $t\ne0$。在复数域取 $t$ 的立方根并吸收到 $\ell_u$ 中，得到实际的立方。反向令两个因子相同，便得到立方的 Hessian 为零；零型也成立。
